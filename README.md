# Quadratic star-stability for 3-graphs without generalized 4-cycles, in Lean 4

Lean 4 proofs of partial results on [Erdős Problem #643](https://www.erdosproblems.com/643) in the case t = 3.

**Author:** Alp Albayrak (Independent Researcher, Istanbul, Turkey; ORCID: `0009-0008-9737-4477`)  
**Version:** 1.0.0  
**License:** MIT (`LICENSE`)  
**Paper:** https://doi.org/10.5281/zenodo.25613139

## Main Results

Let F be an E643-free 3-uniform hypergraph on n vertices (no four distinct edges A, B, C, D in F with A cap B = C cap D = empty and A cup B = C cup D), let S(n) = C(n-1, 2) + floor((n-1)/3) be the star-plus-matching benchmark, and let d = C(n-1, 2) - deg_F(v0) be the missing-link count of a center vertex v0.

1. **Theorem 30 (Quadratic Star-Stability up to d <= floor(n^2/19)):** For every n >= 13 and 2 <= d <= floor(n^2/19), |F| < S(n).
2. **Sharpness at d = 1 (Constructive Witness):** For every k >= 2 and n = 3k, `d1Witness k` is an explicit E643-free 3-graph achieving d = 1 and |F| = S(3k) = C(3k-1, 2) + (k - 1).
3. **Theorems 31A–31D (Global Heavy-Vertex Stability & Füredi Discharge):** Without any upper bound on d (only d >= 2, n >= 13), |F| < S(n) holds unconditionally for h <= 2 (Theorem 31A), for 35h <= 4n under Füredi's bound (Theorem 31B), and Füredi-free when 35h <= 4n and either h <= 12 or 4*(2*d2)^3 <= 81*h^4 via Claim 8 and Loomis–Whitney (Theorem 31C). In particular, Theorem 31D discharges Füredi's hypothesis inside Lean 4 for all 13 <= n <= 103 in Theorem 30.

## Formalization Scope & Integrity Notes

- **Mathematical unconditionality vs. Lean 4 `h_furedi`:** Mathematically, Theorems 30 and 31B are unconditional via Füredi (1984) (f(h;3) <= (7/2)*C(h, 2)). Inside Lean 4, Füredi (1984) is **not** formalized; `theorem30_end_to_end_quadratic_star_stability` and `theorem31B_end_to_end_global_heavy_count` take `h_furedi` as an explicit hypothesis. Theorem 31D discharges `h_furedi` unconditionally inside Lean 4 for all 13 <= n <= 103; for n >= 104 it remains an explicit hypothesis of the Lean theorem.
- **K = 18 clarification:** The failure at (n, d, d0, h) = (13, 9, 0, 3) (LHS = 65 > 60 = RHS) is strictly a breakdown of the relaxed arithmetic core inequalities, **not** a genuine E643-free hypergraph counterexample.
- **Zero external Lean dependencies:** All three `.lean` files compile in standalone pure-Init Lean 4.37.1 with zero external imports, zero `sorry`, zero `decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.

## Layout

- `lean/e643_theorem30.lean` — End-to-end pure-Init Lean 4 proof of Claims 1–7, arithmetic core, and Theorem 30.
- `lean/e643_theorem30_d1_witness.lean` — Constructive pure-Init Lean 4 proof of the d = 1 sharpness witness for all n = 3k (k >= 2).
- `lean/e643_theorem31.lean` — Pure-Init Lean 4 proof of Loomis–Whitney, Claim 8, and Theorems 31A–31D (including 13 <= n <= 103 Füredi discharge).
- `verify_theorem30.py` — Independent Python verification (156 real E643-free 3-graphs, 2,101,565 exhaustive tuples for n in [13, 75], 3,262,806 critical points for n in [76, 200], K = 18 breakdown check, asymptotic threshold table).
- `verify.sh` — Single-command end-to-end verification script.
- `LICENSE` — MIT License.
- `SHA256SUMS.txt` — SHA-256 checksums of the Lean and Python files.

## Checking

Lean 4.37.1 and Python 3 are enough; there are no other dependencies.

```bash
./verify.sh
```

## Status

The results concern 3-graphs that are close to a star; they do not determine f(n;3) and do not resolve Erdős Problem #643. AI systems contributed substantially to the search for the proofs, to the Lean and Python code and to the drafting, under the direction of the author, who is responsible for the content. Not peer reviewed; the proofs have not been read by a human expert.

## References

- T. F. Bloom, *Erdős Problem #643*, https://www.erdosproblems.com/643
- Z. Füredi, *Hypergraphs in which all disjoint pairs have distinct unions*, Combinatorica 4 (1984), 161–168.
- O. Pikhurko and J. Verstraëte, *The maximum size of hypergraphs without generalized 4-cycles*, Journal of Combinatorial Theory, Series A 116 (2009), 637–649. https://doi.org/10.1016/j.jcta.2008.09.002
- P. Frankl and Z. Füredi, *Union-free hypergraphs and probability theory*, European Journal of Combinatorics 5 (1984), 127–131 (Erratum, ibid. 5 (1984), 395).
