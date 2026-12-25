#!/usr/bin/env python3
"""
E643 v2.0.0 Single-Command Deep Trust Verification Kit (Sidecar).

Complements (never replaces or modifies) the frozen Zenodo / GitHub v2.0.0
payload of Erdős Problem #643 (Theorems 32A–32B, DOI 10.5281/zenodo.25618144):
  1. Pre-flight fail-closed checks: required tools, pinned Lean 4.37.1 binary
     (exact version & commit), and external SHA-256 verification of the target
     package BEFORE executing any script from the package.
  2. Ephemeral scratch copy execution (target directory is NEVER written to):
     - Runs the package's existing 4-gate `verify.sh`
     - Stages transparent `templates/lakefile.toml` (and `lean-toolchain` if
       absent, as in the 9-file Zenodo payload) and runs `lake build`
     - Clones (or copies from a verified `--lta-repo`) pinned
       `yasirmahmud/lean-hw-trust` v0.1.0 (`5adc657a...`), verifies exact
       pre-patch `engine.py` SHA-256, applies the transparent 1-line Lean 4.37.1
       compatibility patch strictly inside the scratch copy
     - Runs `lean-trust-audit ci --fail-on C2 --require-replay --self-test`
       and `lean-trust-audit statement --boundary M`
     - Enforces fail-closed invariants on C3-only profiles, `collectAxioms`
       cross-checks, all 12 lexical scan patterns, and `Good`/`Bad` replay
       self-test calibration
  3. Post-run immutability proof: re-runs `sha256sum -c SHA256SUMS.txt` and
     compares the full directory tree digest of the original target package
     against the pre-run snapshot.
  4. Emits both a concise human-readable summary and machine-readable JSON
     evidence (`e643_trust_evidence.json`).
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any

KIT_VERSION = "1.0.0"

# Pinned toolchain & artifact constants
PINNED_LEAN_VERSION = "4.37.1"
PINNED_LEAN_COMMIT = "6be762c4573d467cf3159beda61a8e74cc269a36"
PINNED_LEAN_TOOLCHAIN_LINE = "leanprover/lean4:v4.37.1"

PINNED_E643_GITHUB_COMMIT = "7bc9cb37e4687ee57944dd9609bbd53355554044"
PINNED_E643_ZENODO_DOI = "10.5281/zenodo.25618144"
PINNED_E643_ZENODO_URL = "https://zenodo.org/records/25618144"
PINNED_E643_EXPECTED_THEOREMS = 160
PINNED_E643_EXPECTED_CROSSCHECKS = 8
PINNED_E643_EXPECTED_LEAN_FILES = 2
EXPECTED_SOURCE_SCAN_KEYS: tuple[str, ...] = (
    "admit",
    "axiom_decl",
    "bv_decide",
    "debug_skipKernelTC",
    "decide_native",
    "extern_attr",
    "implemented_by",
    "maxHeartbeats_0",
    "native_decide",
    "ofReduceBool",
    "sorry",
    "unsafe_decl",
)
PINNED_E643_MAIN_THEOREMS = [
    "AlpLab.E643.Furedi1984.theorem32_furedi_1984_bound",
    "AlpLab.E643.Teorem32.theorem32A_unconditional_quadratic_star_stability_all_n",
    "AlpLab.E643.Teorem32.theorem32B_unconditional_global_heavy_count_all_n",
    "AlpLab.E643.Teorem30.D1Witness.theorem30_d1_boundary_witness",
]

PINNED_SHA256SUMS_PROFILES = {
    "zenodo_v2.0.0": {
        "sha256": "9df84f61645477c1f6a61a22b2ece89c53639bf3bf6c686fb42b7ea5d519a546",
        "expected_file_count": 9,
        "source": PINNED_E643_ZENODO_DOI,
    },
    "github_v2.0.0": {
        "sha256": "9b1f7de40c300336fde548539b924de7fb1036ad1ef1e62f1b0eb87e3545e9f2",
        "expected_file_count": 8,
        "source": f"github:alpalbayrak91-boop/erdos643-star-stability@{PINNED_E643_GITHUB_COMMIT}",
    },
}

PINNED_LTA_REPO_URL = "https://github.com/yasirmahmud/lean-hw-trust.git"
PINNED_LTA_TAG = "v0.1.0"
PINNED_LTA_COMMIT = "5adc657a75985fa64abf5205edad5132fd88b116"
PINNED_LTA_SUBDIR = "tool/lean-trust-audit"
PINNED_LTA_ENGINE_REL = "lean_trust_audit/engine.py"
PINNED_LTA_ENGINE_PRE_SHA256 = "e06ed49b7abb8f0056d257838a87c2ee34b3695f88610e9601886037e09a0c19"

ENGINE_OLD_LINE = "    for (c, ci) in env.constants.map₁.toList do"
ENGINE_NEW_LINE = (
    "    for (c, ci) in (env.constants.map₁.fold (init := #[]) "
    "fun acc c ci => acc.push (c, ci)) do"
)

# Distinct fail-closed exit codes
RC_OK = 0
RC_MISSING_DEPENDENCY = 10
RC_LEAN_VERSION_MISMATCH = 11
RC_PACKAGE_INTEGRITY = 12
RC_TOOL_PIN_OR_PATCH = 13
RC_VERIFY_SH_FAILED = 20
RC_LAKE_BUILD_FAILED = 21
RC_DEEP_AUDIT_FAILED = 22
RC_POST_IMMUTABILITY_FAILED = 23


class KitError(Exception):
    def __init__(self, exit_code: int, stage: str, message: str, detail: dict[str, Any] | None = None):
        super().__init__(message)
        self.exit_code = exit_code
        self.stage = stage
        self.message = message
        self.detail = detail or {}


def utc_now_iso() -> str:
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def snapshot_directory_tree(root: pathlib.Path) -> dict[str, Any]:
    entries: list[dict[str, Any]] = []
    for p in sorted(root.rglob("*")):
        rel = p.relative_to(root).as_posix()
        if p.is_symlink():
            entries.append({"path": rel, "type": "symlink", "target": os.readlink(p)})
        elif p.is_file():
            entries.append({"path": rel, "type": "file", "size": p.stat().st_size, "sha256": sha256_file(p)})
        elif p.is_dir():
            entries.append({"path": rel, "type": "dir"})
    canonical = json.dumps(entries, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return {
        "file_count": sum(1 for e in entries if e["type"] == "file"),
        "entry_count": len(entries),
        "tree_sha256": hashlib.sha256(canonical).hexdigest(),
    }


def run_cmd(
    cmd: list[str],
    cwd: pathlib.Path | None = None,
    env: dict[str, str] | None = None,
    log_path: pathlib.Path | None = None,
    timeout: int = 900,
) -> tuple[int, str, str, float]:
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd) if cwd else None,
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        rc = proc.returncode
        stdout = proc.stdout
        stderr = proc.stderr
    except subprocess.TimeoutExpired as exc:
        rc = 124
        stdout = exc.stdout.decode("utf-8", errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        stderr = (
            (exc.stderr.decode("utf-8", errors="replace") if isinstance(exc.stderr, bytes) else (exc.stderr or ""))
            + f"\n[kit] command timed out after {timeout}s"
        )
    elapsed = round(time.monotonic() - t0, 3)
    if log_path is not None:
        log_path.parent.mkdir(parents=True, exist_ok=True)
        log_path.write_text(
            f"$ {' '.join(cmd)}\n"
            f"# cwd={cwd}\n"
            f"# exit_code={rc} elapsed_seconds={elapsed}\n"
            f"--- STDOUT ---\n{stdout}\n"
            f"--- STDERR ---\n{stderr}\n",
            encoding="utf-8",
        )
    return rc, stdout, stderr, elapsed


def verify_sha256sums_on_dir(
    target_dir: pathlib.Path,
    sha256sum_bin: str,
    allow_unpinned: bool,
) -> dict[str, Any]:
    sums_path = target_dir / "SHA256SUMS.txt"
    if not sums_path.is_file():
        raise KitError(
            RC_PACKAGE_INTEGRITY,
            "package_integrity",
            f"Missing SHA256SUMS.txt in target package: {target_dir}",
        )
    sums_sha = sha256_file(sums_path)
    matched_profile = None
    for name, meta in PINNED_SHA256SUMS_PROFILES.items():
        if sums_sha == meta["sha256"]:
            matched_profile = name
            break

    if matched_profile is None and not allow_unpinned:
        expected_list = ", ".join(f"{k}={v['sha256']}" for k, v in PINNED_SHA256SUMS_PROFILES.items())
        raise KitError(
            RC_PACKAGE_INTEGRITY,
            "package_integrity",
            (
                f"SHA256SUMS.txt digest {sums_sha} does not match any pinned E643 v2.0.0 profile "
                f"({expected_list}). Refusing to execute untrusted package scripts (fail-closed)."
            ),
            {"sha256sums_sha256": sums_sha},
        )

    rc, stdout, stderr, elapsed = run_cmd([sha256sum_bin, "-c", "SHA256SUMS.txt"], cwd=target_dir)
    lines = [ln.strip() for ln in stdout.splitlines() if ln.strip()]
    ok_count = sum(1 for ln in lines if ln.endswith(": OK"))
    result = {
        "sha256sums_sha256": sums_sha,
        "matched_profile": matched_profile or "unpinned_override",
        "sha256sum_c_exit_code": rc,
        "checked_entries": len(lines),
        "ok_entries": ok_count,
        "elapsed_seconds": elapsed,
        "stdout": lines,
        "stderr": [ln.strip() for ln in stderr.splitlines() if ln.strip()],
    }
    if rc != 0 or ok_count == 0 or ok_count != len(lines):
        raise KitError(
            RC_PACKAGE_INTEGRITY,
            "package_integrity",
            f"sha256sum -c SHA256SUMS.txt failed in {target_dir} (rc={rc}, ok={ok_count}/{len(lines)})",
            result,
        )
    return result


def resolve_executable(name: str, explicit_path: str | None = None, path_env: str | None = None) -> str:
    if explicit_path:
        p = pathlib.Path(explicit_path)
        if p.is_file() and os.access(p, os.X_OK):
            return str(p.resolve())
        raise KitError(
            RC_MISSING_DEPENDENCY,
            "preflight_dependencies",
            f"Explicit {name} binary not found or not executable: {explicit_path}",
        )
    found = shutil.which(name, path=path_env)
    if not found:
        raise KitError(
            RC_MISSING_DEPENDENCY,
            "preflight_dependencies",
            f"Required executable '{name}' not found on PATH.",
        )
    return str(pathlib.Path(found).resolve())


def check_lean_toolchain(lean_bin: str, lake_bin: str, env: dict[str, str]) -> dict[str, Any]:
    rc_lean, out_lean, err_lean, _ = run_cmd([lean_bin, "--version"], env=env)
    if rc_lean != 0:
        raise KitError(
            RC_LEAN_VERSION_MISMATCH,
            "preflight_lean_version",
            f"Failed to query lean --version (rc={rc_lean}): {err_lean.strip()}",
        )
    lean_ver_line = out_lean.strip().splitlines()[0] if out_lean.strip() else ""
    rc_lake, out_lake, err_lake, _ = run_cmd([lake_bin, "--version"], env=env)
    if rc_lake != 0:
        raise KitError(
            RC_LEAN_VERSION_MISMATCH,
            "preflight_lean_version",
            f"Failed to query lake --version (rc={rc_lake}): {err_lake.strip()}",
        )
    lake_ver_line = out_lake.strip().splitlines()[0] if out_lake.strip() else ""

    ver_ok = f"version {PINNED_LEAN_VERSION}," in lean_ver_line or f"version {PINNED_LEAN_VERSION} " in lean_ver_line
    commit_ok = PINNED_LEAN_COMMIT in lean_ver_line
    info = {
        "lean_bin": lean_bin,
        "lake_bin": lake_bin,
        "lean_version_output": lean_ver_line,
        "lake_version_output": lake_ver_line,
        "expected_version": PINNED_LEAN_VERSION,
        "expected_commit": PINNED_LEAN_COMMIT,
        "version_match": ver_ok,
        "commit_match": commit_ok,
    }
    if not (ver_ok and commit_ok):
        raise KitError(
            RC_LEAN_VERSION_MISMATCH,
            "preflight_lean_version",
            (
                f"Lean toolchain mismatch (fail-closed): expected Lean v{PINNED_LEAN_VERSION} "
                f"(commit {PINNED_LEAN_COMMIT}), got: '{lean_ver_line}'"
            ),
            info,
        )
    return info


def prepare_lta_scratch(
    scratch_root: pathlib.Path,
    git_bin: str,
    lta_repo_local: pathlib.Path | None,
    patch_file: pathlib.Path,
    logs_dir: pathlib.Path,
    env: dict[str, str],
) -> tuple[pathlib.Path, dict[str, Any]]:
    if not patch_file.is_file():
        raise KitError(
            RC_TOOL_PIN_OR_PATCH,
            "prepare_lta",
            f"Compatibility patch file missing: {patch_file}",
        )
    patch_sha = sha256_file(patch_file)

    repo_dir: pathlib.Path
    source_mode: str
    if lta_repo_local is not None:
        if not lta_repo_local.is_dir():
            raise KitError(
                RC_TOOL_PIN_OR_PATCH,
                "prepare_lta",
                f"--lta-repo path does not exist or is not a directory: {lta_repo_local}",
            )
        repo_dir = lta_repo_local.resolve()
        source_mode = "local_checkout"
        rc_head, out_head, err_head, _ = run_cmd([git_bin, "-C", str(repo_dir), "rev-parse", "HEAD"], env=env)
        if rc_head != 0:
            raise KitError(
                RC_TOOL_PIN_OR_PATCH,
                "prepare_lta",
                f"--lta-repo is not a valid git repository: {err_head.strip()}",
            )
        actual_commit = out_head.strip()
        if actual_commit != PINNED_LTA_COMMIT:
            raise KitError(
                RC_TOOL_PIN_OR_PATCH,
                "prepare_lta",
                (
                    f"lean-hw-trust commit mismatch in --lta-repo (fail-closed): "
                    f"expected {PINNED_LTA_COMMIT}, got {actual_commit}"
                ),
                {"expected_commit": PINNED_LTA_COMMIT, "actual_commit": actual_commit},
            )
        rc_st, out_st, _, _ = run_cmd([git_bin, "-C", str(repo_dir), "status", "--porcelain"], env=env)
        if rc_st != 0 or out_st.strip():
            raise KitError(
                RC_TOOL_PIN_OR_PATCH,
                "prepare_lta",
                (
                    "Local --lta-repo has uncommitted modifications (fail-closed). "
                    "Use a clean checkout at the pinned commit so third-party code is never silently altered."
                ),
                {"git_status_porcelain": out_st.splitlines()},
            )
    else:
        repo_dir = scratch_root / "lta_upstream_clone"
        source_mode = "git_clone"
        rc_cl, _, err_cl, _ = run_cmd(
            [git_bin, "clone", "--quiet", PINNED_LTA_REPO_URL, str(repo_dir)],
            env=env,
            log_path=logs_dir / "lta_git_clone.log",
        )
        if rc_cl != 0:
            raise KitError(
                RC_TOOL_PIN_OR_PATCH,
                "prepare_lta",
                f"Failed to clone {PINNED_LTA_REPO_URL} (rc={rc_cl}): {err_cl.strip()}",
            )
        rc_co, _, err_co, _ = run_cmd(
            [git_bin, "-C", str(repo_dir), "checkout", "--quiet", PINNED_LTA_COMMIT],
            env=env,
        )
        if rc_co != 0:
            raise KitError(
                RC_TOOL_PIN_OR_PATCH,
                "prepare_lta",
                f"Failed to checkout pinned commit {PINNED_LTA_COMMIT}: {err_co.strip()}",
            )
        rc_head, out_head, _, _ = run_cmd([git_bin, "-C", str(repo_dir), "rev-parse", "HEAD"], env=env)
        actual_commit = out_head.strip()
        if rc_head != 0 or actual_commit != PINNED_LTA_COMMIT:
            raise KitError(
                RC_TOOL_PIN_OR_PATCH,
                "prepare_lta",
                f"Cloned commit verification failed: expected {PINNED_LTA_COMMIT}, got {actual_commit}",
            )

    tool_src = repo_dir / PINNED_LTA_SUBDIR
    if not (tool_src / PINNED_LTA_ENGINE_REL).is_file():
        raise KitError(
            RC_TOOL_PIN_OR_PATCH,
            "prepare_lta",
            f"Expected {PINNED_LTA_SUBDIR}/{PINNED_LTA_ENGINE_REL} not found in {repo_dir}",
        )

    lta_scratch = scratch_root / "lta_tool_scratch"
    shutil.copytree(tool_src, lta_scratch)

    engine_path = lta_scratch / PINNED_LTA_ENGINE_REL
    pre_sha = sha256_file(engine_path)
    if pre_sha != PINNED_LTA_ENGINE_PRE_SHA256:
        raise KitError(
            RC_TOOL_PIN_OR_PATCH,
            "prepare_lta",
            (
                f"Unpatched engine.py SHA-256 mismatch (fail-closed): "
                f"expected {PINNED_LTA_ENGINE_PRE_SHA256}, got {pre_sha}"
            ),
            {"expected_sha256": PINNED_LTA_ENGINE_PRE_SHA256, "actual_sha256": pre_sha},
        )

    src_text = engine_path.read_text(encoding="utf-8")
    occurrences = src_text.count(ENGINE_OLD_LINE)
    if occurrences != 1:
        raise KitError(
            RC_TOOL_PIN_OR_PATCH,
            "prepare_lta",
            f"Expected exactly 1 occurrence of Lean 4.37.1 compatibility target line, found {occurrences}.",
        )
    patched_text = src_text.replace(ENGINE_OLD_LINE, ENGINE_NEW_LINE, 1)
    engine_path.write_text(patched_text, encoding="utf-8")
    post_sha = sha256_file(engine_path)

    meta = {
        "repo_url": PINNED_LTA_REPO_URL,
        "tag": PINNED_LTA_TAG,
        "commit": PINNED_LTA_COMMIT,
        "source_mode": source_mode,
        "third_party_source_mutated": False,
        "patch_applied_in_scratch_only": True,
        "patch_file": str(patch_file.name),
        "patch_sha256": patch_sha,
        "patch_reason": (
            "Lean 4.37.1 changed env.constants.map₁ to Lean.ImportedConsts ConstantInfo, "
            "removing .toList; replacing map₁.toList with map₁.fold restores compatibility "
            "without altering any audit semantics."
        ),
        "engine_pre_patch_sha256": pre_sha,
        "engine_post_patch_sha256": post_sha,
    }
    return lta_scratch, meta


def _load_json_dict(path: pathlib.Path, ci_rc: int) -> dict[str, Any]:
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise KitError(
            RC_DEEP_AUDIT_FAILED,
            "deep_audit_validate",
            f"Malformed JSON in {path.name} (ci_rc={ci_rc}): {exc}",
            {"ci_exit_code": ci_rc, "file": path.name, "parse_error": str(exc)},
        ) from exc
    if not isinstance(data, dict):
        raise KitError(
            RC_DEEP_AUDIT_FAILED,
            "deep_audit_validate",
            f"Expected JSON object in {path.name}, got {type(data).__name__} (ci_rc={ci_rc}).",
            {"ci_exit_code": ci_rc, "file": path.name, "actual_type": type(data).__name__},
        )
    return data


def _require_int(value: Any, field: str, ci_rc: int) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        try:
            if isinstance(value, bool) or value is None:
                raise TypeError("bool/None not valid integer counter")
            return int(value)
        except (TypeError, ValueError) as exc:
            raise KitError(
                RC_DEEP_AUDIT_FAILED,
                "deep_audit_validate",
                f"Invalid integer value for {field}: {value!r} (ci_rc={ci_rc}).",
                {"ci_exit_code": ci_rc, "field": field, "raw_value": repr(value)},
            ) from exc
    return value


def validate_deep_audit_outputs(
    lta_out: pathlib.Path,
    ci_rc: int,
    is_pinned_target: bool,
) -> dict[str, Any]:
    summary_path = lta_out / "summary.json"
    replay_path = lta_out / "replay.json"
    scan_path = lta_out / "source_scan.json"

    missing_files = [
        p.name for p in (summary_path, replay_path, scan_path) if not p.is_file()
    ]
    if missing_files:
        raise KitError(
            RC_DEEP_AUDIT_FAILED,
            "deep_audit_validate",
            f"lean-trust-audit did not produce required output file(s): {', '.join(missing_files)} (ci_rc={ci_rc}).",
            {"ci_exit_code": ci_rc, "missing_files": missing_files},
        )

    summary = _load_json_dict(summary_path, ci_rc)
    replay = _load_json_dict(replay_path, ci_rc)
    scan = _load_json_dict(scan_path, ci_rc)

    raw_profiles = summary.get("profiles", {})
    if not isinstance(raw_profiles, dict):
        raise KitError(
            RC_DEEP_AUDIT_FAILED,
            "deep_audit_validate",
            f"summary.json 'profiles' must be an object, got {type(raw_profiles).__name__}.",
            {"ci_exit_code": ci_rc},
        )
    profiles = {str(k): _require_int(v, f"summary.profiles[{k!r}]", ci_rc) for k, v in raw_profiles.items()}

    theorems = summary.get("theorems", [])
    if not isinstance(theorems, list):
        raise KitError(
            RC_DEEP_AUDIT_FAILED,
            "deep_audit_validate",
            f"summary.json 'theorems' must be a list, got {type(theorems).__name__}.",
            {"ci_exit_code": ci_rc},
        )
    theorem_count = len(theorems)
    c3_count = profiles.get("C3", 0)
    non_c3_count = sum(v for k, v in profiles.items() if k != "C3")

    cross = summary.get("crosschecks", {})
    if not isinstance(cross, dict):
        raise KitError(
            RC_DEEP_AUDIT_FAILED,
            "deep_audit_validate",
            f"summary.json 'crosschecks' must be an object, got {type(cross).__name__}.",
            {"ci_exit_code": ci_rc},
        )
    cross_count = _require_int(cross.get("count", 0), "summary.crosschecks.count", ci_rc)
    cross_mismatches = _require_int(cross.get("mismatches", -1), "summary.crosschecks.mismatches", ci_rc)

    raw_counts = scan.get("counts")
    if isinstance(raw_counts, dict):
        scan_counts = {str(k): _require_int(v, f"source_scan.counts[{k!r}]", ci_rc) for k, v in raw_counts.items()}
    else:
        scan_counts = {}
    missing_scan_keys = [k for k in EXPECTED_SOURCE_SCAN_KEYS if k not in scan_counts]
    nonzero_scan = {k: v for k, v in scan_counts.items() if v != 0}
    scan_lean_files = _require_int(scan.get("lean_files", 0), "source_scan.lean_files", ci_rc)

    self_test = replay.get("self_test")
    if not isinstance(self_test, dict):
        self_test = {}
    good_entry = self_test.get("Good") if isinstance(self_test.get("Good"), dict) else {}
    bad_entry = self_test.get("Bad") if isinstance(self_test.get("Bad"), dict) else {}
    good_valid = bool(good_entry.get("valid", False))
    bad_valid = bool(bad_entry.get("valid", False))
    modules = replay.get("modules")
    if not isinstance(modules, list):
        modules = []
    modules_all_passed = bool(modules) and all(
        isinstance(m, dict) and m.get("status") == "passed" and m.get("exit_code") == 0 for m in modules
    )

    findings = {
        "ci_exit_code": ci_rc,
        "theorem_count": theorem_count,
        "profiles": profiles,
        "c3_count": c3_count,
        "non_c3_count": non_c3_count,
        "crosschecks": {"count": cross_count, "mismatches": cross_mismatches},
        "source_scan_file_present": True,
        "source_scan_key_count": len(scan_counts),
        "source_scan_expected_key_count": len(EXPECTED_SOURCE_SCAN_KEYS),
        "source_scan_missing_keys": missing_scan_keys,
        "source_scan_lean_files": scan_lean_files,
        "source_scan_counts": scan_counts,
        "source_scan_nonzero": nonzero_scan,
        "replay_backend": replay.get("backend"),
        "replay_self_test": self_test,
        "replay_modules": modules,
        "replay_all_passed": modules_all_passed,
    }

    failures: list[str] = []
    if ci_rc != 0:
        failures.append(f"lean-trust-audit ci returned non-zero exit code {ci_rc}")
    if theorem_count == 0:
        failures.append("0 theorems audited")
    if is_pinned_target and theorem_count != PINNED_E643_EXPECTED_THEOREMS:
        failures.append(f"expected {PINNED_E643_EXPECTED_THEOREMS} theorems, audited {theorem_count}")
    if non_c3_count != 0 or c3_count != theorem_count:
        failures.append(f"non-C3 theorems detected: profiles={profiles}")
    if cross_count <= 0 or cross_mismatches != 0:
        failures.append(f"collectAxioms cross-check failed: count={cross_count}, mismatches={cross_mismatches}")
    if is_pinned_target and cross_count != PINNED_E643_EXPECTED_CROSSCHECKS:
        failures.append(
            f"expected {PINNED_E643_EXPECTED_CROSSCHECKS} collectAxioms cross-checks on pinned target, got {cross_count}"
        )
    if not isinstance(raw_counts, dict) or missing_scan_keys:
        failures.append(
            f"source_scan.json missing {len(missing_scan_keys)}/{len(EXPECTED_SOURCE_SCAN_KEYS)} expected lexical keys: {missing_scan_keys}"
        )
    if scan_lean_files <= 0:
        failures.append(f"source_scan.json reported lean_files={scan_lean_files}")
    if is_pinned_target and scan_lean_files != PINNED_E643_EXPECTED_LEAN_FILES:
        failures.append(
            f"expected {PINNED_E643_EXPECTED_LEAN_FILES} scanned Lean files on pinned target, got {scan_lean_files}"
        )
    if nonzero_scan:
        failures.append(f"lexical source scan hits detected: {nonzero_scan}")
    if not (good_valid and bad_valid):
        failures.append(f"replay self-test calibration failed: Good={good_valid}, Bad={bad_valid}")
    if not modules_all_passed:
        failures.append(f"kernel replay failed for one or more modules: {modules}")

    findings["validation_failures"] = failures
    if failures:
        raise KitError(
            RC_DEEP_AUDIT_FAILED,
            "deep_audit_validate",
            "; ".join(failures),
            findings,
        )
    return findings


def validate_statement_output(
    rc_st: int,
    out_st: str,
    err_st: str,
    is_pinned_target: bool,
) -> dict[str, Any]:
    text = out_st.strip()
    has_c3m = "**Profile:** C3/M" in text
    info = {
        "exit_code": rc_st,
        "output_bytes": len(out_st.encode("utf-8")),
        "has_c3m_profile": has_c3m,
    }
    failures: list[str] = []
    if rc_st != 0:
        failures.append(f"lean-trust-audit statement returned non-zero exit code {rc_st}: {err_st.strip()[:200]}")
    if not text:
        failures.append("lean-trust-audit statement produced empty stdout")
    if is_pinned_target and not has_c3m:
        failures.append("trust statement missing expected '**Profile:** C3/M' header on pinned target")
    if failures:
        info["validation_failures"] = failures
        raise KitError(
            RC_DEEP_AUDIT_FAILED,
            "deep_audit_statement",
            "; ".join(failures),
            info,
        )
    return info


PINNED_E643_SCOPE_CAVEAT = (
    "Covers all 160 theorems in e643_theorem30_d1_witness.lean and "
    "e643_theorem32_unconditional.lean (Lean 4.37.1 kernel-only C3 with standard axioms "
    "[Classical.choice, Quot.sound, propext] and leanchecker replay). Semantic correspondence "
    "between the Lean definitions and Erdos643_Theorem32_Unconditional_Star_Stability.pdf/.tex "
    "remains human-reviewed; lake check is excluded due to container bwrap hangs."
)


def format_portable_trust_statement(
    raw_text: str,
    scratch_dir: pathlib.Path,
    is_pinned_target: bool,
) -> str:
    """Convert raw upstream statement output into a portable 5-line C3/M statement.

    Preserves verbatim Profile, Headline theorems/axioms, and Trusted boundary lines,
    replaces the ephemeral scratch path with the portable single-command replay, and
    fills the upstream TO BE FILLED caveat on pinned E643 v2.0.0 targets.
    """
    scratch_str = str(scratch_dir)
    out_lines: list[str] = []
    for ln in raw_text.strip().splitlines():
        if ln.startswith("**Build + replay command:**"):
            out_lines.append(
                "**Build + replay command:** bash ./verify_e643_trust.sh "
                "<path-to-e643-v2.0.0-package> --out ./e643_trust_out "
                "(runs verify.sh, scratch lake build, and lean-trust-audit ci "
                "--fail-on C2 --require-replay --self-test on modules "
                "e643_theorem30_d1_witness e643_theorem32_unconditional)"
            )
        elif ln.startswith("**Scope caveat:**") and "TO BE FILLED" in ln and is_pinned_target:
            out_lines.append(f"**Scope caveat:** {PINNED_E643_SCOPE_CAVEAT}")
        else:
            out_lines.append(ln.replace(scratch_str, "<scratch-package-copy>"))
    return "\n".join(out_lines) + "\n"


def render_human_summary(ev: dict[str, Any]) -> str:
    lines = [
        "=== E643 v2.0.0 Deep Trust Verification Kit ===",
        f"Status         : {ev['overall_status']} (exit_code={ev['exit_code']})",
        f"Timestamp (UTC): {ev['timestamp_utc']}",
        f"Target package : {ev['target_package']}",
        f"Pinned profile : {ev.get('pre_integrity', {}).get('matched_profile', 'N/A')}",
    ]
    if ev.get("lean_toolchain"):
        lt = ev["lean_toolchain"]
        lines.append(f"Lean toolchain : {lt.get('lean_version_output', 'N/A')}")
    if ev.get("pre_integrity"):
        pi = ev["pre_integrity"]
        lines.append(
            f"Pre-run SHA256 : {pi['ok_entries']}/{pi['checked_entries']} OK "
            f"(SHA256SUMS.txt={pi['sha256sums_sha256'][:16]}...)"
        )
    if ev.get("baseline_verify_sh"):
        bv = ev["baseline_verify_sh"]
        lines.append(
            f"Baseline verify: executed={bv['executed']} rc={bv['exit_code']} "
            f"({bv.get('elapsed_seconds', 0)}s)"
        )
    if ev.get("lake_build"):
        lb = ev["lake_build"]
        lines.append(f"Scratch build  : lake build rc={lb['exit_code']} ({lb.get('elapsed_seconds', 0)}s)")
    if ev.get("deep_audit"):
        da = ev["deep_audit"]
        lines.append(
            f"Deep audit     : {da['c3_count']}/{da['theorem_count']} C3 kernel-only | "
            f"collectAxioms={da['crosschecks']['count']} (mismatches={da['crosschecks']['mismatches']}) | "
            f"lexical_hits={sum(int(v) for v in da['source_scan_counts'].values())}/{len(da['source_scan_counts'])}"
        )
        st = da.get("replay_self_test") or {}
        lines.append(
            f"Kernel replay  : backend={da.get('replay_backend')} | "
            f"self_test Good={(st.get('Good') or {}).get('valid')} Bad={(st.get('Bad') or {}).get('valid')} | "
            f"modules_passed={da.get('replay_all_passed')}"
        )
    if ev.get("post_integrity"):
        post = ev["post_integrity"]
        lines.append(
            f"Post-run SHA256: {post['ok_entries']}/{post['checked_entries']} OK | "
            f"target_immutable={ev.get('target_immutable')}"
        )
    if ev["overall_status"] != "PASS":
        lines.append(f"Failure stage  : {ev.get('failure_stage')}")
        lines.append(f"Failure reason : {ev.get('failure_reason')}")
    lines.append(f"JSON evidence  : {ev['output_files']['evidence_json']}")
    return "\n".join(lines) + "\n"


def run_verify(args: argparse.Namespace) -> int:
    kit_dir = pathlib.Path(__file__).resolve().parent
    target_dir = pathlib.Path(args.package).resolve()
    out_dir = pathlib.Path(args.out).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    logs_dir = out_dir / "logs"
    logs_dir.mkdir(parents=True, exist_ok=True)

    evidence: dict[str, Any] = {
        "schema_version": 1,
        "kit_version": KIT_VERSION,
        "timestamp_utc": utc_now_iso(),
        "overall_status": "FAIL",
        "exit_code": 1,
        "failure_stage": None,
        "failure_reason": None,
        "target_package": str(target_dir),
        "allow_unpinned_target": bool(args.allow_unpinned_target),
        "skip_baseline_verify": bool(args.skip_baseline_verify),
        "pinned_versions": {
            "e643_github_commit": PINNED_E643_GITHUB_COMMIT,
            "e643_zenodo_doi": PINNED_E643_ZENODO_DOI,
            "e643_zenodo_url": PINNED_E643_ZENODO_URL,
            "lean_version": PINNED_LEAN_VERSION,
            "lean_commit": PINNED_LEAN_COMMIT,
            "lean_hw_trust_tag": PINNED_LTA_TAG,
            "lean_hw_trust_commit": PINNED_LTA_COMMIT,
        },
        "baseline_verify_sh": {"executed": False, "exit_code": None},
        "target_immutable": None,
        "output_files": {
            "evidence_json": str(out_dir / "e643_trust_evidence.json"),
            "human_summary": str(out_dir / "human_summary.txt"),
        },
    }

    try:
        if not target_dir.is_dir():
            raise KitError(
                RC_PACKAGE_INTEGRITY,
                "package_integrity",
                f"Target package directory does not exist: {target_dir}",
            )

        # Build subprocess PATH (if --lean-bin is given, prepend its directory so lake & leanchecker match)
        base_env = os.environ.copy()
        path_env = base_env.get("PATH", "")
        if args.lean_bin:
            lean_resolved = pathlib.Path(args.lean_bin).resolve()
            lean_dir = str(lean_resolved.parent)
            path_env = f"{lean_dir}{os.pathsep}{path_env}" if path_env else lean_dir
            base_env["PATH"] = path_env
            if (
                not base_env.get("ELAN_HOME")
                and len(lean_resolved.parents) >= 4
                and lean_resolved.parents[2].name == "toolchains"
            ):
                base_env["ELAN_HOME"] = str(lean_resolved.parents[3])

        # 1. Pre-flight dependency checks
        sha256sum_bin = resolve_executable("sha256sum", path_env=path_env)
        git_bin = resolve_executable("git", path_env=path_env)
        lean_bin = resolve_executable("lean", explicit_path=args.lean_bin, path_env=path_env)
        lake_bin = resolve_executable(
            "lake",
            explicit_path=str(pathlib.Path(lean_bin).parent / "lake") if args.lean_bin else None,
            path_env=path_env,
        )
        evidence["executables"] = {
            "python3": sys.executable,
            "sha256sum": sha256sum_bin,
            "git": git_bin,
            "lean": lean_bin,
            "lake": lake_bin,
        }

        # 2. Pre-flight Lean toolchain pin check
        evidence["lean_toolchain"] = check_lean_toolchain(lean_bin, lake_bin, base_env)

        # 3. Pre-flight package integrity check (BEFORE running verify.sh!)
        pre_integrity = verify_sha256sums_on_dir(target_dir, sha256sum_bin, args.allow_unpinned_target)
        pre_tree = snapshot_directory_tree(target_dir)
        evidence["pre_integrity"] = pre_integrity
        evidence["pre_tree_snapshot"] = pre_tree
        is_pinned_target = pre_integrity["matched_profile"] in PINNED_SHA256SUMS_PROFILES

        # 4. Run everything in an ephemeral scratch directory (never write to target_dir)
        with tempfile.TemporaryDirectory(prefix="e643_trust_kit_") as tmp_str:
            tmp_root = pathlib.Path(tmp_str)
            pkg_scratch = tmp_root / "e643_pkg_scratch"
            shutil.copytree(target_dir, pkg_scratch)

            # 4a. Existing 4-gate verify.sh
            if not args.skip_baseline_verify:
                verify_env = base_env.copy()
                verify_env["LEAN_BIN"] = lean_bin
                rc_v, _, _, el_v = run_cmd(
                    ["bash", str(pkg_scratch / "verify.sh")],
                    cwd=pkg_scratch,
                    env=verify_env,
                    log_path=logs_dir / "verify_sh.log",
                )
                evidence["baseline_verify_sh"] = {
                    "executed": True,
                    "exit_code": rc_v,
                    "elapsed_seconds": el_v,
                    "log": str(logs_dir / "verify_sh.log"),
                }
                if rc_v != 0:
                    raise KitError(
                        RC_VERIFY_SH_FAILED,
                        "baseline_verify_sh",
                        f"Existing package verify.sh failed in scratch copy (rc={rc_v}). See {logs_dir / 'verify_sh.log'}.",
                        evidence["baseline_verify_sh"],
                    )

            # 4b. Stage transparent lakefile.toml (and lean-toolchain if absent) in scratch copy ONLY
            lakefile_tpl = kit_dir / "templates" / "lakefile.toml"
            if not lakefile_tpl.is_file():
                raise KitError(RC_TOOL_PIN_OR_PATCH, "stage_lakefile", f"Missing template: {lakefile_tpl}")
            shutil.copy2(lakefile_tpl, pkg_scratch / "lakefile.toml")
            staged_toolchain = False
            if not (pkg_scratch / "lean-toolchain").is_file():
                (pkg_scratch / "lean-toolchain").write_text(PINNED_LEAN_TOOLCHAIN_LINE + "\n", encoding="utf-8")
                staged_toolchain = True
            evidence["scratch_overlay"] = {
                "applied_to_target_package": False,
                "lakefile_template": "templates/lakefile.toml",
                "lakefile_sha256": sha256_file(lakefile_tpl),
                "lakefile_reason": (
                    "E643 v2.0.0 is standalone pure-Init Lean 4 without a lakefile.toml; "
                    "lake build and lean-trust-audit require a minimal 7-line lakefile.toml "
                    "declaring the two roots under srcDir = 'lean'."
                ),
                "staged_lean_toolchain_in_scratch": staged_toolchain,
            }

            # 4c. lake build in scratch copy
            rc_lb, _, err_lb, el_lb = run_cmd(
                [lake_bin, "build"],
                cwd=pkg_scratch,
                env=base_env,
                log_path=logs_dir / "lake_build.log",
            )
            evidence["lake_build"] = {
                "exit_code": rc_lb,
                "elapsed_seconds": el_lb,
                "log": str(logs_dir / "lake_build.log"),
            }
            if rc_lb != 0:
                raise KitError(
                    RC_LAKE_BUILD_FAILED,
                    "lake_build",
                    f"lake build failed in scratch copy (rc={rc_lb}): {err_lb.strip()[:300]}",
                    evidence["lake_build"],
                )

            # 4d. Prepare pinned lean-trust-audit v0.1.0 with scratch-only Lean 4.37.1 patch
            lta_scratch, lta_meta = prepare_lta_scratch(
                scratch_root=tmp_root,
                git_bin=git_bin,
                lta_repo_local=pathlib.Path(args.lta_repo) if args.lta_repo else None,
                patch_file=kit_dir / "patches" / "engine_lean437_compat.patch",
                logs_dir=logs_dir,
                env=base_env,
            )
            evidence["lean_trust_audit_tool"] = lta_meta

            # 4e. Run lean-trust-audit ci --fail-on C2 --require-replay --self-test
            lta_out = out_dir / "lta_out"
            if lta_out.exists():
                shutil.rmtree(lta_out)
            lta_out.mkdir(parents=True, exist_ok=True)

            lta_env = base_env.copy()
            lta_env["PYTHONPATH"] = str(lta_scratch) + (
                os.pathsep + lta_env["PYTHONPATH"] if lta_env.get("PYTHONPATH") else ""
            )

            ci_cmd = [
                sys.executable,
                "-m",
                "lean_trust_audit",
                "ci",
                str(pkg_scratch),
                "--out",
                str(lta_out),
                "--fail-on",
                "C2",
                "--require-replay",
                "--self-test",
                "--jobs",
                str(args.jobs),
            ]
            rc_ci, _, _, el_ci = run_cmd(
                ci_cmd,
                cwd=pkg_scratch,
                env=lta_env,
                log_path=logs_dir / "lta_ci.log",
            )
            deep_audit = validate_deep_audit_outputs(lta_out, rc_ci, is_pinned_target)
            deep_audit["ci_elapsed_seconds"] = el_ci
            deep_audit["ci_log"] = str(logs_dir / "lta_ci.log")
            evidence["deep_audit"] = deep_audit
            evidence["output_files"]["lta_summary_json"] = str(lta_out / "summary.json")
            evidence["output_files"]["lta_theorems_tsv"] = str(lta_out / "theorems.tsv")
            evidence["output_files"]["lta_replay_json"] = str(lta_out / "replay.json")
            evidence["output_files"]["lta_source_scan_json"] = str(lta_out / "source_scan.json")

            # 4f. Generate standardized 5-line C3/M Trust Statement for the 4 main theorems
            stmt_cmd = [
                sys.executable,
                "-m",
                "lean_trust_audit",
                "statement",
                str(pkg_scratch),
                "--out",
                str(lta_out),
                "--boundary",
                "M",
                "--theorem",
                *PINNED_E643_MAIN_THEOREMS,
            ]
            rc_st, out_st, err_st, el_st = run_cmd(
                stmt_cmd,
                cwd=pkg_scratch,
                env=lta_env,
                log_path=logs_dir / "lta_statement.log",
            )
            stmt_info = validate_statement_output(rc_st, out_st, err_st, is_pinned_target)
            raw_stmt_path = lta_out / "trust_statements_raw.md"
            raw_stmt_path.write_text(out_st, encoding="utf-8")
            portable_stmt = format_portable_trust_statement(out_st, pkg_scratch, is_pinned_target)
            stmt_path = out_dir / "trust_statements.md"
            stmt_path.write_text(portable_stmt, encoding="utf-8")
            stmt_info["elapsed_seconds"] = el_st
            stmt_info["log"] = str(logs_dir / "lta_statement.log")
            stmt_info["raw_output_path"] = str(raw_stmt_path)
            stmt_info["portable_output_bytes"] = len(portable_stmt.encode("utf-8"))
            stmt_info["contains_placeholder"] = "TO BE FILLED" in portable_stmt
            stmt_info["contains_scratch_path"] = str(pkg_scratch) in portable_stmt
            evidence["output_files"]["trust_statements_md"] = str(stmt_path)
            evidence["output_files"]["lta_trust_statements_raw_md"] = str(raw_stmt_path)
            evidence["trust_statement"] = stmt_info

        # 5. Post-run immutability verification on the original target package
        post_integrity = verify_sha256sums_on_dir(target_dir, sha256sum_bin, args.allow_unpinned_target)
        post_tree = snapshot_directory_tree(target_dir)
        evidence["post_integrity"] = post_integrity
        evidence["post_tree_snapshot"] = post_tree
        immutable = (
            pre_tree["tree_sha256"] == post_tree["tree_sha256"]
            and pre_integrity["sha256sums_sha256"] == post_integrity["sha256sums_sha256"]
            and post_integrity["sha256sum_c_exit_code"] == 0
        )
        evidence["target_immutable"] = immutable
        if not immutable:
            raise KitError(
                RC_POST_IMMUTABILITY_FAILED,
                "post_immutability",
                "Target package directory changed during verification run (fail-closed).",
                {"pre_tree": pre_tree, "post_tree": post_tree},
            )

        evidence["overall_status"] = "PASS"
        evidence["exit_code"] = RC_OK

    except KitError as err:
        evidence["overall_status"] = "FAIL"
        evidence["exit_code"] = err.exit_code
        evidence["failure_stage"] = err.stage
        evidence["failure_reason"] = err.message
        if err.detail:
            evidence["failure_detail"] = err.detail
    except Exception as exc:
        evidence["overall_status"] = "FAIL"
        evidence["exit_code"] = 1
        evidence["failure_stage"] = "unexpected_internal_error"
        evidence["failure_reason"] = f"{type(exc).__name__}: {exc}"

    # Always write machine-readable JSON evidence and human-readable summary
    ev_path = out_dir / "e643_trust_evidence.json"
    ev_path.write_text(json.dumps(evidence, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    summary_text = render_human_summary(evidence)
    (out_dir / "human_summary.txt").write_text(summary_text, encoding="utf-8")
    sys.stdout.write(summary_text)
    return int(evidence["exit_code"])


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="e643_trust_kit.py",
        description="Single-command deep trust verification kit for frozen E643 v2.0.0.",
    )
    sub = p.add_subparsers(dest="command", required=True)
    v = sub.add_parser("verify", help="Run pre-flight, verify.sh, lake build, lean-trust-audit, and immutability proof.")
    v.add_argument("--package", required=True, help="Path to the frozen E643 v2.0.0 package directory.")
    v.add_argument("--out", default="./e643_trust_out", help="Output directory for JSON evidence, logs, and summary.")
    v.add_argument("--lta-repo", default=None, help="Optional path to a clean local checkout of yasirmahmud/lean-hw-trust at pinned commit.")
    v.add_argument("--lean-bin", default=None, help="Optional explicit path to the pinned Lean 4.37.1 binary.")
    v.add_argument("--jobs", type=int, default=2, help="Parallel worker count for lean-trust-audit (default: 2).")
    v.add_argument(
        "--allow-unpinned-target",
        action="store_true",
        help="Allow running against a non-pinned/modified SHA256SUMS.txt (strictly for negative/regression testing).",
    )
    v.add_argument(
        "--skip-baseline-verify",
        action="store_true",
        help="Skip running package verify.sh (strictly for isolated deep-audit regression tests).",
    )
    return p


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.command == "verify":
        return run_verify(args)
    return 2


if __name__ == "__main__":
    sys.exit(main())
