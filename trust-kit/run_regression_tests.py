#!/usr/bin/env python3
"""
Automated regression & negative-proof test suite for the E643 v2.0.0 Deep Trust Verification Kit.

Tests:
  T1_clean_zenodo_v2          : Frozen Zenodo v2.0.0 (9 files) -> RC=0, 160/160 C3, immutable
  T2_clean_github_v2          : Frozen GitHub v2.0.0 (8 files, optional) -> RC=0, 160/160 C3, immutable
  T3_fail_closed_lean_version : Mismatched Lean binary -> RC=11, verify.sh never run
  T4_fail_closed_missing_dep  : Missing lean/lake on PATH -> RC=10, verify.sh never run
  T5_fail_closed_tool_dirty   : Dirty/tampered lean-hw-trust checkout -> RC=13
  T6_fail_closed_pkg_tamper   : 1-byte tamper in verify.sh -> RC=12, verify.sh never run
  T7_negative_skipKernelTC    : Injected debug.skipKernelTC false proof -> RC=22 (replay + lexical)
  T8_negative_ofReduceBool    : Injected native_decide / Lean.ofReduceBool -> RC=22 (C2 + lexical)
  T9_negative_custom_axiom    : Injected custom axiom -> RC=20 (verify.sh) AND RC=22 (deep audit C0)
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def reseal_sha256sums(pkg_dir: pathlib.Path) -> None:
    sums_path = pkg_dir / "SHA256SUMS.txt"
    old_lines = [ln.strip() for ln in sums_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    new_lines = []
    for ln in old_lines:
        parts = ln.split(None, 1)
        rel = parts[1].lstrip("*")
        digest = sha256_file(pkg_dir / rel)
        new_lines.append(f"{digest}  {rel}")
    sums_path.write_text("\n".join(new_lines) + "\n", encoding="utf-8")


def run_kit(
    kit_script: pathlib.Path,
    extra_args: list[str],
    out_dir: pathlib.Path,
    env: dict[str, str] | None = None,
) -> tuple[int, dict[str, Any], float]:
    t0 = time.monotonic()
    cmd = [sys.executable, str(kit_script), "verify", "--out", str(out_dir), *extra_args]
    proc = subprocess.run(cmd, capture_output=True, text=True, env=env)
    elapsed = round(time.monotonic() - t0, 3)
    ev_path = out_dir / "e643_trust_evidence.json"
    ev = json.loads(ev_path.read_text(encoding="utf-8")) if ev_path.is_file() else {}
    return proc.returncode, ev, elapsed


def main() -> int:
    ap = argparse.ArgumentParser(description="Run E643 v2.0.0 trust kit regression & negative tests.")
    ap.add_argument("--zenodo-pkg", required=True, help="Path to frozen Zenodo v2.0.0 package.")
    ap.add_argument("--github-pkg", default=None, help="Optional path to frozen GitHub v2.0.0 repo.")
    ap.add_argument("--lean-bin", required=True, help="Path to pinned Lean 4.37.1 binary.")
    ap.add_argument("--bad-lean-bin", required=True, help="Path to a mismatched Lean binary (e.g. 4.15.0).")
    ap.add_argument("--lta-repo", required=True, help="Path to clean local lean-hw-trust v0.1.0 checkout.")
    ap.add_argument("--out", required=True, help="Output directory for regression_report.json and logs.")
    ap.add_argument("--jobs", type=int, default=2)
    args = ap.parse_args()

    kit_dir = pathlib.Path(__file__).resolve().parent
    kit_script = kit_dir / "e643_trust_kit.py"
    zenodo_pkg = pathlib.Path(args.zenodo_pkg).resolve()
    out_root = pathlib.Path(args.out).resolve()
    out_root.mkdir(parents=True, exist_ok=True)

    results: list[dict[str, Any]] = []

    def record(name: str, passed: bool, rc: int, expected_rc: int, elapsed: float, detail: dict[str, Any]) -> None:
        results.append(
            {
                "test": name,
                "passed": passed,
                "actual_rc": rc,
                "expected_rc": expected_rc,
                "elapsed_seconds": elapsed,
                "detail": detail,
            }
        )
        mark = "PASS" if passed else "FAIL"
        print(f"[{mark}] {name}: rc={rc} (expected {expected_rc}) [{elapsed}s]", flush=True)

    with tempfile.TemporaryDirectory(prefix="e643_reg_") as tmp_str:
        tmp = pathlib.Path(tmp_str)

        # T1: Clean Zenodo v2.0.0
        rc, ev, el = run_kit(
            kit_script,
            ["--package", str(zenodo_pkg), "--lean-bin", args.lean_bin, "--lta-repo", args.lta_repo, "--jobs", str(args.jobs)],
            out_root / "T1_clean_zenodo_v2",
        )
        da = ev.get("deep_audit", {})
        ok = (
            rc == 0
            and ev.get("overall_status") == "PASS"
            and da.get("c3_count") == 160
            and da.get("theorem_count") == 160
            and da.get("crosschecks", {}).get("mismatches") == 0
            and sum(int(v) for v in da.get("source_scan_counts", {}).values()) == 0
            and ev.get("target_immutable") is True
            and (out_root / "T1_clean_zenodo_v2" / "trust_statements.md").is_file()
            and "TO BE FILLED" not in (out_root / "T1_clean_zenodo_v2" / "trust_statements.md").read_text(encoding="utf-8")
            and "e643_pkg_scratch" not in (out_root / "T1_clean_zenodo_v2" / "trust_statements.md").read_text(encoding="utf-8")
            and "verify_e643_trust.sh" in (out_root / "T1_clean_zenodo_v2" / "trust_statements.md").read_text(encoding="utf-8")
            and (out_root / "T1_clean_zenodo_v2" / "lta_out" / "trust_statements_raw.md").is_file()
        )
        record("T1_clean_zenodo_v2", ok, rc, 0, el, {
            "profile": ev.get("pre_integrity", {}).get("matched_profile"),
            "c3": f"{da.get('c3_count')}/{da.get('theorem_count')}",
            "crosschecks": da.get("crosschecks"),
            "target_immutable": ev.get("target_immutable"),
        })

        # T2: Clean GitHub v2.0.0 (optional)
        if args.github_pkg:
            rc, ev, el = run_kit(
                kit_script,
                ["--package", str(pathlib.Path(args.github_pkg).resolve()), "--lean-bin", args.lean_bin, "--lta-repo", args.lta_repo, "--jobs", str(args.jobs)],
                out_root / "T2_clean_github_v2",
            )
            da = ev.get("deep_audit", {})
            ok = (
                rc == 0
                and ev.get("overall_status") == "PASS"
                and da.get("c3_count") == 160
                and ev.get("target_immutable") is True
            )
            record("T2_clean_github_v2", ok, rc, 0, el, {
                "profile": ev.get("pre_integrity", {}).get("matched_profile"),
                "c3": f"{da.get('c3_count')}/{da.get('theorem_count')}",
                "target_immutable": ev.get("target_immutable"),
            })

        # T3: Fail-closed Lean version mismatch
        rc, ev, el = run_kit(
            kit_script,
            ["--package", str(zenodo_pkg), "--lean-bin", args.bad_lean_bin, "--lta-repo", args.lta_repo],
            out_root / "T3_fail_closed_lean_version",
        )
        ok = (
            rc == 11
            and ev.get("failure_stage") == "preflight_lean_version"
            and ev.get("baseline_verify_sh", {}).get("executed") is False
        )
        record("T3_fail_closed_lean_version", ok, rc, 11, el, {
            "failure_stage": ev.get("failure_stage"),
            "failure_reason": ev.get("failure_reason"),
            "verify_sh_executed": ev.get("baseline_verify_sh", {}).get("executed"),
        })

        # T4: Fail-closed missing dependency (PATH without lean/lake)
        empty_bin = tmp / "empty_bin"
        empty_bin.mkdir()
        for needed in ("sha256sum", "git"):
            src_exe = shutil.which(needed)
            if src_exe:
                os.symlink(src_exe, empty_bin / needed)
        restricted_env = os.environ.copy()
        restricted_env["PATH"] = str(empty_bin)
        rc, ev, el = run_kit(
            kit_script,
            ["--package", str(zenodo_pkg), "--lta-repo", args.lta_repo],
            out_root / "T4_fail_closed_missing_dep",
            env=restricted_env,
        )
        ok = (
            rc == 10
            and ev.get("failure_stage") == "preflight_dependencies"
            and ev.get("baseline_verify_sh", {}).get("executed") is False
        )
        record("T4_fail_closed_missing_dep", ok, rc, 10, el, {
            "failure_stage": ev.get("failure_stage"),
            "failure_reason": ev.get("failure_reason"),
        })

        # T5: Fail-closed tampered/dirty lean-hw-trust checkout
        dirty_lta = tmp / "dirty_lta"
        shutil.copytree(args.lta_repo, dirty_lta)
        eng = dirty_lta / "tool/lean-trust-audit/lean_trust_audit/engine.py"
        eng.write_text(eng.read_text(encoding="utf-8") + "\n# tamper\n", encoding="utf-8")
        rc, ev, el = run_kit(
            kit_script,
            ["--package", str(zenodo_pkg), "--lean-bin", args.lean_bin, "--lta-repo", str(dirty_lta), "--skip-baseline-verify"],
            out_root / "T5_fail_closed_tool_dirty",
        )
        ok = rc == 13 and ev.get("failure_stage") == "prepare_lta"
        record("T5_fail_closed_tool_dirty", ok, rc, 13, el, {
            "failure_stage": ev.get("failure_stage"),
            "failure_reason": ev.get("failure_reason"),
        })

        # T6: Fail-closed tampered package (1 byte changed in verify.sh, NOT resealed)
        tampered_pkg = tmp / "tampered_pkg"
        shutil.copytree(zenodo_pkg, tampered_pkg)
        vsh = tampered_pkg / "verify.sh"
        vsh.write_text(vsh.read_text(encoding="utf-8") + "\n# tampered\n", encoding="utf-8")
        rc, ev, el = run_kit(
            kit_script,
            ["--package", str(tampered_pkg), "--lean-bin", args.lean_bin, "--lta-repo", args.lta_repo],
            out_root / "T6_fail_closed_pkg_tamper",
        )
        ok = (
            rc == 12
            and ev.get("failure_stage") == "package_integrity"
            and ev.get("baseline_verify_sh", {}).get("executed") is False
        )
        record("T6_fail_closed_pkg_tamper", ok, rc, 12, el, {
            "failure_stage": ev.get("failure_stage"),
            "failure_reason": ev.get("failure_reason"),
            "verify_sh_executed": ev.get("baseline_verify_sh", {}).get("executed"),
        })

        # T7: Negative proof violation — debug.skipKernelTC (full pipeline WITHOUT --skip-baseline-verify:
        # proves baseline verify.sh PASSES with rc=0 while deep trust kit REJECTS with rc=22 via replay + lexical scan!)
        neg_skip = tmp / "neg_skip_tc"
        shutil.copytree(zenodo_pkg, neg_skip)
        wfile = neg_skip / "lean/e643_theorem30_d1_witness.lean"
        wfile.write_text(
            "import Lean\n"
            + wfile.read_text(encoding="utf-8")
            + "\nsection NegTestSkip\n"
            + "open Lean Elab Command in\n"
            + "set_option debug.skipKernelTC true in\n"
            + "run_cmd liftCoreM <| addDecl (.thmDecl { name := `neg_bad_skip, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })\n"
            + "theorem neg_bad_skip_use : False := neg_bad_skip\n"
            + "end NegTestSkip\n",
            encoding="utf-8",
        )
        reseal_sha256sums(neg_skip)
        rc, ev, el = run_kit(
            kit_script,
            [
                "--package", str(neg_skip),
                "--lean-bin", args.lean_bin,
                "--lta-repo", args.lta_repo,
                "--allow-unpinned-target",
                "--jobs", str(args.jobs),
            ],
            out_root / "T7_negative_skipKernelTC",
        )
        fd = ev.get("failure_detail", {})
        ok = (
            rc == 22
            and ev.get("baseline_verify_sh", {}).get("exit_code") == 0
            and ev.get("failure_stage") == "deep_audit_validate"
            and fd.get("replay_all_passed") is False
            and int((fd.get("source_scan_nonzero") or {}).get("debug_skipKernelTC", 0)) >= 1
        )
        record("T7_negative_skipKernelTC", ok, rc, 22, el, {
            "baseline_verify_sh_rc": ev.get("baseline_verify_sh", {}).get("exit_code"),
            "failure_reason": ev.get("failure_reason"),
            "source_scan_nonzero": fd.get("source_scan_nonzero"),
            "replay_all_passed": fd.get("replay_all_passed"),
        })

        # T8: Negative proof violation — native_decide / Lean.ofReduceBool (C2)
        neg_native = tmp / "neg_native_decide"
        shutil.copytree(zenodo_pkg, neg_native)
        wfile = neg_native / "lean/e643_theorem30_d1_witness.lean"
        wfile.write_text(
            wfile.read_text(encoding="utf-8")
            + "\nsection NegTestNative\ntheorem neg_bad_native : (1 + 1 == 2) = true := by native_decide\nend NegTestNative\n",
            encoding="utf-8",
        )
        reseal_sha256sums(neg_native)
        rc, ev, el = run_kit(
            kit_script,
            [
                "--package", str(neg_native),
                "--lean-bin", args.lean_bin,
                "--lta-repo", args.lta_repo,
                "--allow-unpinned-target",
                "--skip-baseline-verify",
                "--jobs", str(args.jobs),
            ],
            out_root / "T8_negative_ofReduceBool",
        )
        fd = ev.get("failure_detail", {})
        ok = (
            rc == 22
            and ev.get("failure_stage") == "deep_audit_validate"
            and int((fd.get("profiles") or {}).get("C2", 0)) >= 1
            and int((fd.get("source_scan_nonzero") or {}).get("native_decide", 0)) >= 1
        )
        record("T8_negative_ofReduceBool", ok, rc, 22, el, {
            "failure_reason": ev.get("failure_reason"),
            "profiles": fd.get("profiles"),
            "source_scan_nonzero": fd.get("source_scan_nonzero"),
        })

        # T9: Negative proof violation — custom axiom (tested both at baseline verify.sh RC=20 and deep audit RC=22)
        neg_ax = tmp / "neg_custom_axiom"
        shutil.copytree(zenodo_pkg, neg_ax)
        wfile = neg_ax / "lean/e643_theorem30_d1_witness.lean"
        wfile.write_text(
            wfile.read_text(encoding="utf-8")
            + "\nsection NegTestAxiom\naxiom neg_forged_axiom : False\ntheorem neg_bad_ax : False := neg_forged_axiom\nend NegTestAxiom\n",
            encoding="utf-8",
        )
        reseal_sha256sums(neg_ax)
        rc_b, ev_b, el_b = run_kit(
            kit_script,
            ["--package", str(neg_ax), "--lean-bin", args.lean_bin, "--lta-repo", args.lta_repo, "--allow-unpinned-target"],
            out_root / "T9a_negative_axiom_baseline",
        )
        ok_b = rc_b == 20 and ev_b.get("failure_stage") == "baseline_verify_sh"
        record("T9a_negative_axiom_baseline", ok_b, rc_b, 20, el_b, {
            "failure_stage": ev_b.get("failure_stage"),
        })

        rc_d, ev_d, el_d = run_kit(
            kit_script,
            [
                "--package", str(neg_ax),
                "--lean-bin", args.lean_bin,
                "--lta-repo", args.lta_repo,
                "--allow-unpinned-target",
                "--skip-baseline-verify",
                "--jobs", str(args.jobs),
            ],
            out_root / "T9b_negative_axiom_deep_audit",
        )
        fd_d = ev_d.get("failure_detail", {})
        ok_d = (
            rc_d == 22
            and ev_d.get("failure_stage") == "deep_audit_validate"
            and int((fd_d.get("profiles") or {}).get("C0", 0)) >= 1
            and int((fd_d.get("source_scan_nonzero") or {}).get("axiom_decl", 0)) >= 1
        )
        record("T9b_negative_axiom_deep_audit", ok_d, rc_d, 22, el_d, {
            "profiles": fd_d.get("profiles"),
            "source_scan_nonzero": fd_d.get("source_scan_nonzero"),
        })

        # T10: Fail-closed lean-trust-audit statement error / empty / missing C3/M
        sys.path.insert(0, str(kit_dir))
        import e643_trust_kit as kit_mod

        t0 = time.monotonic()
        t10_checks = []
        for label, st_rc, st_out, st_err in [
            ("nonzero_rc", 3, "", "statement error"),
            ("empty_stdout", 0, "   \n", ""),
            ("missing_c3m", 0, "**Profile:** C2/M\n", ""),
        ]:
            try:
                kit_mod.validate_statement_output(st_rc, st_out, st_err, is_pinned_target=True)
                t10_checks.append((label, False, 0, None))
            except kit_mod.KitError as ke:
                t10_checks.append((label, ke.exit_code == 22 and ke.stage == "deep_audit_statement", ke.exit_code, ke.stage))
        el_10 = round(time.monotonic() - t0, 3)
        ok_10 = all(c[1] for c in t10_checks)
        record("T10_fail_closed_statement_error", ok_10, 22 if ok_10 else 0, 22, el_10, {
            "subcases": [{"case": c[0], "passed": c[1], "rc": c[2], "stage": c[3]} for c in t10_checks],
        })

        # T11: Fail-closed collectAxioms cross-check shortfall on pinned target (e.g. 4 instead of 8)
        t0 = time.monotonic()
        shortfall_dir = tmp / "lta_crosscheck_shortfall"
        shutil.copytree(out_root / "T1_clean_zenodo_v2" / "lta_out", shortfall_dir)
        s_json = shortfall_dir / "summary.json"
        s_data = json.loads(s_json.read_text(encoding="utf-8"))
        s_data["crosschecks"]["count"] = 4
        s_json.write_text(json.dumps(s_data), encoding="utf-8")
        try:
            kit_mod.validate_deep_audit_outputs(shortfall_dir, ci_rc=0, is_pinned_target=True)
            rc_11, stage_11, reason_11 = 0, None, "unexpectedly passed"
        except kit_mod.KitError as ke:
            rc_11, stage_11, reason_11 = ke.exit_code, ke.stage, ke.message
        el_11 = round(time.monotonic() - t0, 3)
        ok_11 = rc_11 == 22 and stage_11 == "deep_audit_validate" and "expected 8 collectAxioms" in reason_11
        record("T11_fail_closed_crosscheck_shortfall", ok_11, rc_11, 22, el_11, {
            "failure_stage": stage_11,
            "failure_reason": reason_11,
        })

        # T12: Fail-closed source_scan.json missing / empty counts / partial keys / lean_files shortfall
        t0 = time.monotonic()
        t12_checks = []
        for label, mutator, expected_substr in [
            ("missing_file", lambda p: (p / "source_scan.json").unlink(), "source_scan.json"),
            (
                "empty_counts",
                lambda p: (p / "source_scan.json").write_text(
                    json.dumps({"counts": {}, "files": [], "lean_files": 2}), encoding="utf-8"
                ),
                "missing 12/12 expected lexical keys",
            ),
            (
                "single_zero_key",
                lambda p: (p / "source_scan.json").write_text(
                    json.dumps({"counts": {"sorry": 0}, "files": [], "lean_files": 2}), encoding="utf-8"
                ),
                "missing 11/12 expected lexical keys",
            ),
            (
                "lean_files_shortfall",
                lambda p: (p / "source_scan.json").write_text(
                    json.dumps({
                        "counts": {k: 0 for k in kit_mod.EXPECTED_SOURCE_SCAN_KEYS},
                        "files": [],
                        "lean_files": 1,
                    }),
                    encoding="utf-8",
                ),
                "expected 2 scanned Lean files",
            ),
        ]:
            scan_dir = tmp / f"lta_source_scan_{label}"
            shutil.copytree(out_root / "T1_clean_zenodo_v2" / "lta_out", scan_dir)
            mutator(scan_dir)
            try:
                kit_mod.validate_deep_audit_outputs(scan_dir, ci_rc=0, is_pinned_target=True)
                t12_checks.append((label, False, 0, None, "unexpectedly passed"))
            except kit_mod.KitError as ke:
                passed_sub = (
                    ke.exit_code == 22
                    and ke.stage == "deep_audit_validate"
                    and expected_substr in ke.message
                )
                t12_checks.append((label, passed_sub, ke.exit_code, ke.stage, ke.message))
        el_12 = round(time.monotonic() - t0, 3)
        ok_12 = all(c[1] for c in t12_checks)
        record("T12_fail_closed_source_scan_incomplete", ok_12, 22 if ok_12 else 0, 22, el_12, {
            "subcases": [
                {"case": c[0], "passed": c[1], "rc": c[2], "stage": c[3], "reason": c[4]}
                for c in t12_checks
            ],
        })

        # T13: Fail-closed corrupt JSON / wrong-type counters + end-to-end stale PASS --out overwrite
        t0 = time.monotonic()
        t13_checks = []
        for label, mutator, expected_substr in [
            (
                "corrupt_summary_json",
                lambda p: (p / "summary.json").write_text("{truncated bad json", encoding="utf-8"),
                "Malformed JSON in summary.json",
            ),
            (
                "non_int_crosscheck_count",
                lambda p: (p / "summary.json").write_text(
                    json.dumps({
                        **json.loads((p / "summary.json").read_text(encoding="utf-8")),
                        "crosschecks": {"count": "eight", "mismatches": 0},
                    }),
                    encoding="utf-8",
                ),
                "Invalid integer value for summary.crosschecks.count",
            ),
            (
                "non_dict_source_scan_root",
                lambda p: (p / "source_scan.json").write_text("[]", encoding="utf-8"),
                "Expected JSON object in source_scan.json",
            ),
        ]:
            bad_dir = tmp / f"lta_corrupt_{label}"
            shutil.copytree(out_root / "T1_clean_zenodo_v2" / "lta_out", bad_dir)
            mutator(bad_dir)
            try:
                kit_mod.validate_deep_audit_outputs(bad_dir, ci_rc=0, is_pinned_target=True)
                t13_checks.append((label, False, 0, None, "unexpectedly passed"))
            except kit_mod.KitError as ke:
                passed_sub = (
                    ke.exit_code == 22
                    and ke.stage == "deep_audit_validate"
                    and expected_substr in ke.message
                )
                t13_checks.append((label, passed_sub, ke.exit_code, ke.stage, ke.message))

        # End-to-end stale-PASS overwrite via run_verify(): pre-seed --out with T1 PASS evidence,
        # intercept the lean-trust-audit ci step to write corrupt summary.json, and confirm RC=22
        # with zero traceback and fresh FAIL evidence replacing the stale PASS file on disk.
        stale_out = out_root / "T13_stale_out_e2e"
        if stale_out.exists():
            shutil.rmtree(stale_out)
        shutil.copytree(out_root / "T1_clean_zenodo_v2", stale_out)
        pre_ev = json.loads((stale_out / "e643_trust_evidence.json").read_text(encoding="utf-8"))
        assert pre_ev.get("overall_status") == "PASS"

        e2e_harness = (
            "import pathlib, sys\n"
            f"sys.path.insert(0, {str(kit_dir)!r})\n"
            "import e643_trust_kit as k\n"
            "orig_run_cmd = k.run_cmd\n"
            "def fake_run_cmd(cmd, cwd=None, env=None, log_path=None, timeout=900):\n"
            "    if len(cmd) >= 4 and cmd[1:4] == ['-m', 'lean_trust_audit', 'ci']:\n"
            "        out_idx = cmd.index('--out') + 1\n"
            "        lta_out = pathlib.Path(cmd[out_idx])\n"
            "        (lta_out / 'summary.json').write_text('{corrupt_e2e', encoding='utf-8')\n"
            "        (lta_out / 'replay.json').write_text('{}', encoding='utf-8')\n"
            "        (lta_out / 'source_scan.json').write_text('{}', encoding='utf-8')\n"
            "        return 0, '', '', 0.01\n"
            "    return orig_run_cmd(cmd, cwd=cwd, env=env, log_path=log_path, timeout=timeout)\n"
            "k.run_cmd = fake_run_cmd\n"
            "rc = k.main(['verify', '--package', "
            f"{str(zenodo_pkg)!r}, '--lean-bin', {str(args.lean_bin)!r}, "
            f"'--lta-repo', {str(args.lta_repo)!r}, '--skip-baseline-verify', "
            f"'--out', {str(stale_out)!r}])\n"
            "sys.exit(rc)\n"
        )
        proc_e2e = subprocess.run([sys.executable, "-c", e2e_harness], capture_output=True, text=True)
        post_ev = json.loads((stale_out / "e643_trust_evidence.json").read_text(encoding="utf-8"))
        e2e_ok = (
            proc_e2e.returncode == 22
            and "Traceback" not in proc_e2e.stderr
            and post_ev.get("overall_status") == "FAIL"
            and post_ev.get("exit_code") == 22
            and post_ev.get("failure_stage") == "deep_audit_validate"
            and "Malformed JSON in summary.json" in (post_ev.get("failure_reason") or "")
        )
        t13_checks.append((
            "e2e_stale_pass_overwrite",
            e2e_ok,
            proc_e2e.returncode,
            post_ev.get("failure_stage"),
            post_ev.get("failure_reason"),
        ))

        el_13 = round(time.monotonic() - t0, 3)
        ok_13 = all(c[1] for c in t13_checks)
        record("T13_fail_closed_corrupt_json_and_stale_out", ok_13, 22 if ok_13 else 0, 22, el_13, {
            "subcases": [
                {"case": c[0], "passed": c[1], "rc": c[2], "stage": c[3], "reason": c[4]}
                for c in t13_checks
            ],
        })

    passed_count = sum(1 for r in results if r["passed"])
    report = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "total_tests": len(results),
        "passed_tests": passed_count,
        "all_passed": passed_count == len(results),
        "results": results,
    }
    (out_root / "regression_report.json").write_text(
        json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    print(f"\nRegression Summary: {passed_count}/{len(results)} PASSED", flush=True)
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
