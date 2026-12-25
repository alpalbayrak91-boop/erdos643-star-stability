# Unconditional Quadratic Star-Stability for 3-Graphs Without Generalized 4-Cycles (Erdős Problem #643) in Pure-Init Lean 4

Self-contained, pure-Init Lean 4 formalization of **Füredi (1984) (r = 3)** and unconditional quadratic star-stability (**Theorems 32A–32B**) for [Erdős Problem #643](https://www.erdosproblems.com/643) (t = 3).

**Author:** Alp Albayrak (Independent Researcher, Istanbul, Türkiye; ORCID: `0009-0008-9737-4477`)  
**Version:** 2.0.0  
**License:** MIT (`LICENSE`)  
**Zenodo Release (v2.0.0):** https://doi.org/10.5281/zenodo.25618144  
**Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25613138

## What Changed in Version 2.0.0

1. **Füredi (1984) (r = 3) formalized inside pure-Init Lean 4:** `AlpLab.E643.Furedi1984.theorem32_furedi_1984_bound` proves `2*|F| <= 7*C(h, 2)` for every E643-free 3-graph with zero external imports and zero `h_furedi` assumptions.
2. **Fully unconditional Theorems 32A and 32B (all n >= 13):**
   - **Theorem 32A** (`theorem32A_unconditional_quadratic_star_stability_all_n`): For every `n >= 13` and every `2 <= d <= floor(n^2/19)`, `|F| < S(n) = C(n-1, 2) + floor((n-1)/3)`.
   - **Theorem 32B** (`theorem32B_unconditional_global_heavy_count_all_n`): For every `n >= 13`, every `d >= 2` (no upper bound on `d`), and `35*h <= 4*n`, `|F| < S(n)`.
   - **Sharpness at d = 1** (`theorem30_d1_boundary_witness`): For every `k >= 2` and `n = 3*k`, an explicit E643-free 3-graph achieves `d = 1` and `|F| = S(3*k)`.
3. **Hardened verification (`verify.sh`):** Verifies SHA-256 checksums, statically rejects `sorry`, `admit`, `decide` tactic, `native_decide`, custom `axiom`, `unsafe`, `implemented_by`, and `extern`, compiles both Lean 4 files with `-DwarningAsError=true`, parses all `#print axioms` blocks against the allowlist `{propext, Classical.choice, Quot.sound}` and exact required theorem names, and runs `verify_theorem30.py`.

## Layout

- `lean/e643_theorem32_unconditional.lean` — Pure-Init Lean 4.37.1 proof of Füredi (1984) r = 3, Theorem 32A, and Theorem 32B (4,820 lines; SHA-256 `a3c9cf83b93ac01f6baf3cc59de164e569f6d973848d99a319be16cdc3b03cd5`).
- `lean/e643_theorem30_d1_witness.lean` — Pure-Init Lean 4.37.1 constructive d = 1 sharpness witness (`40b8aa685c0bb9bd403fc795fa8daee6685ad8bf6d0f4ab71f608d1f22cbafbe`).
- `verify.sh` — End-to-end integrity, static audit, Lean 4.37.1 compilation + `#print axioms` allowlist check, and Python verification.
- `verify_theorem30.py` — Independent numerical and graph-level verification (156 real E643-free 3-graphs, 5.36M discrete/critical parameter checks for K = 19, and K = 18 arithmetic-core witness `(13, 9, 0, 3, 65, 60)`).
- `CITATION.cff`, `lean-toolchain`, `LICENSE`, `SHA256SUMS.txt`.

## Reproducing All Checks

```bash
./verify.sh
```

Requires Lean 4.37.1 (`lean-toolchain`: `leanprover/lean4:v4.37.1`) and Python 3. No Mathlib or external Lean dependencies are required.
