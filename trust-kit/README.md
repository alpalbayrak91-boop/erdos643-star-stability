# E643 v2.0.0 Deep Trust Verification Kit (Companion Sidecar)

A standalone, single-command verification kit that **complements** (and never modifies) the frozen **Erdős Problem #643 v2.0.0** release:

- **Zenodo v2.0.0:** `10.5281/zenodo.25618144` (`https://zenodo.org/records/25618144`, `SHA256SUMS.txt` SHA-256 `9df84f61645477c1f6a61a22b2ece89c53639bf3bf6c686fb42b7ea5d519a546`, 9 files)
- **GitHub v2.0.0:** `alpalbayrak91-boop/erdos643-star-stability` tag `v2.0.0`, commit `7bc9cb37e4687ee57944dd9609bbd53355554044` (`SHA256SUMS.txt` SHA-256 `9b1f7de40c300336fde548539b924de7fb1036ad1ef1e62f1b0eb87e3545e9f2`, 8 files)

The frozen package's own `./verify.sh` checks SHA-256 integrity, an 8-pattern static scan, `lean -DwarningAsError=true` with `#print axioms` on the 4 main theorems, and `verify_theorem30.py`. This companion kit runs `./verify.sh` **and** adds a deep kernel-trust audit via pinned **`lean-trust-audit` v0.1.0** (`yasirmahmud/lean-hw-trust`, commit `5adc657a75985fa64abf5205edad5132fd88b116`):

- Independent **`leanchecker` kernel replay** with calibrated `Good`/`Bad` self-test (catches `set_option debug.skipKernelTC true`, which `#print axioms` and `verify.sh` cannot detect).
- Full **160/160 theorem-level `C3` (kernel-only)** trust classification across both Lean modules, with `Lean.collectAxioms` cross-checks (8/8, 0 mismatches).
- Expanded **12-pattern lexical scan** (adding `debug.skipKernelTC`, `ofReduceBool`, `bv_decide`, `maxHeartbeats 0`).
- **Pre- and post-run immutability proof**: never writes a single byte to the target package directory; records `sha256sum -c SHA256SUMS.txt` and full directory tree SHA-256 before and after execution into `e643_trust_evidence.json`.

---

## Prerequisites

- **OS:** Linux (x86_64) or macOS with `bash` and `sha256sum`
- **Python:** 3.8+ (pure standard library; **zero** `pip` packages required)
- **Git:** 2.x (used to clone and verify pinned `yasirmahmud/lean-hw-trust@5adc657a...`; optional offline mode via `--lta-repo`)
- **Lean 4 (pinned):** `v4.37.1` (`commit 6be762c4573d467cf3159beda61a8e74cc269a36`) with matching `lake` and `leanchecker`
  - Example via `elan`: `elan toolchain install leanprover/lean4:v4.37.1`
- No Go, Rust/Cargo, or `/dev/kvm` is required.

---

## Single-Command Quickstart

1. Clone this repository (for `trust-kit/`) and download the frozen Zenodo v2.0.0 archive:
   ```bash
   git clone https://github.com/alpalbayrak91-boop/erdos643-star-stability.git
   curl -L -o erdos643-v2.0.0.tar.gz \
     "https://zenodo.org/api/records/25618144/files/erdos643-theorem32-unconditional-v2.0.0.tar.gz/content"
   tar -xzf erdos643-v2.0.0.tar.gz
   ```
2. Run the kit in one command (works from any directory, even if the kit is on a `noexec` mount):
   ```bash
   bash ./erdos643-star-stability/trust-kit/verify_e643_trust.sh \
     ./paket_20261224_e643_teori32_unconditional \
     --out ./e643_trust_out
   ```
   *(If you are already inside `erdos643-star-stability/trust-kit`, run `bash ./verify_e643_trust.sh ../../paket_20261224_e643_teori32_unconditional --out ../../e643_trust_out`.)*

### Optional Flags

- `--lean-bin /path/to/lean` — Point directly to a pinned Lean `v4.37.1` binary (automatically prepends its directory to `PATH` and infers `ELAN_HOME` when inside an `elan` `toolchains/` tree).
- `--lta-repo /path/to/lean-hw-trust` — Use a clean offline local checkout of `yasirmahmud/lean-hw-trust` at commit `5adc657a75985fa64abf5205edad5132fd88b116` (the checkout is verified clean and **never** mutated).
- `--jobs N` — Parallel workers for `lean-trust-audit` (default: `2`).

---

## Example Output

```text
=== E643 v2.0.0 Deep Trust Verification Kit ===
Status         : PASS (exit_code=0)
Timestamp (UTC): 2026-12-25T08:56:38Z
Target package : /path/to/paket_20261224_e643_teori32_unconditional
Pinned profile : zenodo_v2.0.0
Lean toolchain : Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)
Pre-run SHA256 : 9/9 OK (SHA256SUMS.txt=9df84f61645477c1...)
Baseline verify: executed=True rc=0 (27.86s)
Scratch build  : lake build rc=0 (18.207s)
Deep audit     : 160/160 C3 kernel-only | collectAxioms=8 (mismatches=0) | lexical_hits=0/12
Kernel replay  : backend=leanchecker | self_test Good=True Bad=True | modules_passed=True
Post-run SHA256: 9/9 OK | target_immutable=True
JSON evidence  : /path/to/e643_trust_out/e643_trust_evidence.json
```

All outputs are persisted under `--out`:

- `e643_trust_evidence.json` — Machine-readable evidence (pinned commits, pre/post SHA-256 and tree digests, patch hashes, `verify.sh`/`lake build`/`lean-trust-audit` metrics, and failure details on any non-zero exit).
- `human_summary.txt` — Human-readable summary matching stdout.
- `trust_statements.md` — Portable 5-line `C3/M` Trust Statement for the 4 headline theorems (with portable single-command replay and E643 v2.0.0 scope caveat filled; untouched raw upstream tool output is preserved in `lta_out/trust_statements_raw.md`).
- `lta_out/` — Raw `summary.json`, `theorems.tsv`, `replay.json`, `source_scan.json`, and `summary.md`.
- `logs/` — Full stdout/stderr logs for `verify.sh`, `lake build`, `lean-trust-audit ci`, and `statement`.

---

## Why Temporary `lakefile.toml` and the 1-Line Patch Are Needed

Both overlays are **explicit, auditable files in this kit** and are applied **only inside an ephemeral `tempfile.TemporaryDirectory` scratch copy**:

1. **`templates/lakefile.toml` (7 lines):** Frozen E643 v2.0.0 is a standalone pure-`Init` Lean 4 release without a `lakefile.toml` (and the 9-file Zenodo archive omits `lean-toolchain`). Both `lake build` and `lean-trust-audit` require a `lakefile.toml` declaring `srcDir = "lean"` and the two module roots. Staging it in the scratch copy preserves the frozen Zenodo bytes untouched (`0` bytes changed in `.lean` or target directory).
2. **`patches/engine_lean437_compat.patch` (1 line):** Upstream `lean-trust-audit v0.1.0` (`5adc657a...`) iterates `env.constants.map₁.toList` in `tool/lean-trust-audit/lean_trust_audit/engine.py` (line 69). Lean `4.37.1` changed `env.constants.map₁` to `Lean.ImportedConsts ConstantInfo`, removing `.toList`. Before patching the scratch copy, the kit verifies the exact pre-patch SHA-256 of `engine.py` (`e06ed49b7abb8f0056d257838a87c2ee34b3695f88610e9601886037e09a0c19`) and replaces only line 69 with `map₁.fold`, failing closed (`RC=13`) on any mismatch. Any user-supplied `--lta-repo` is never modified.

---

## Fail-Closed Exit Codes

| Exit Code | Stage | Meaning |
|---:|---|---|
| `0` | `PASS` | All pre-flight, `verify.sh`, `lake build`, deep audit, replay self-test, and post-run immutability checks passed. |
| `10` | `preflight_dependencies` | Required executable (`lean`, `lake`, `git`, `sha256sum`) missing on `PATH`. |
| `11` | `preflight_lean_version` | Lean binary does not match pinned `v4.37.1` (`6be762c4573d467cf3159beda61a8e74cc269a36`). |
| `12` | `package_integrity` | Target `SHA256SUMS.txt` missing, unpinned, or `sha256sum -c` failed (`verify.sh` is **never** executed). |
| `13` | `prepare_lta` | `lean-hw-trust` commit mismatch, dirty `--lta-repo`, or `engine.py` pre-patch SHA-256 mismatch. |
| `20` | `baseline_verify_sh` | Package `verify.sh` failed in scratch copy. |
| `21` | `lake_build` | `lake build` failed in scratch copy. |
| `22` | `deep_audit_validate` / `deep_audit_statement` | `lean-trust-audit ci` or `statement` failed (non-zero RC, empty output, or missing `C3/M`), non-`C3` theorem detected, `collectAxioms` count ≠ 8 (pinned) or mismatch > 0, `source_scan.json` missing/incomplete (<12 expected keys or `lean_files` ≠ 2 on pinned), lexical hit > 0, or `leanchecker` replay/self-test failed. |
| `23` | `post_immutability` | Target package directory changed during verification. |

---

## Regression & Negative-Proof Suite

Run the 14-scenario automated suite (clean Zenodo v2.0.0, clean GitHub v2.0.0, Lean mismatch, missing dependency, dirty tool checkout, tampered package, plus deliberate `debug.skipKernelTC`, `native_decide`/`Lean.ofReduceBool`, custom `axiom`, `statement` error, `collectAxioms` cross-check shortfall, missing/incomplete `source_scan.json`, and corrupt JSON / wrong-type counter with stale-`PASS` `--out` overwrite injections):

```bash
python3 run_regression_tests.py \
  --zenodo-pkg /path/to/paket_20261224_e643_teori32_unconditional \
  --github-pkg /path/to/erdos643-star-stability \
  --lean-bin /path/to/lean-4.37.1/bin/lean \
  --bad-lean-bin /path/to/other-lean/bin/lean \
  --lta-repo /path/to/clean-lean-hw-trust-v0.1.0 \
  --out ./regression_out
```

Notably, test `T7_negative_skipKernelTC` proves that a forged `False` theorem using `set_option debug.skipKernelTC true` **passes** the frozen `verify.sh` (`RC=0`), and is then **rejected** by this kit (`RC=22`) via both `leanchecker` kernel replay failure and the `debug_skipKernelTC` lexical scan.

---

## Known Limitations

- **Model-to-paper equivalence (`M`):** Deep kernel replay proves that all 160 Lean theorems are accepted by the Lean 4.37.1 kernel with standard axioms `[propext, Classical.choice, Quot.sound]` only; it does not mechanically verify that the Lean definitions match the prose statements in the PDF/LaTeX paper.
- **No `lake check`:** Lean 4.37.1's `lake check` hangs inside container `bwrap` sandboxes and is intentionally excluded; `leanchecker` replay with `Good`/`Bad` self-test calibration provides the independent kernel check instead.
- **Network vs. offline:** First-time execution without `--lta-repo` requires HTTPS access to clone `yasirmahmud/lean-hw-trust`. Supplying `--lta-repo` runs completely offline.
