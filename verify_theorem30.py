#!/usr/bin/env python3
"""
Erdos #643 (t=3) Teorem 30 — Uctan Uca Bagimsiz Dogrulama ve Karsi-Ornek Taramasi
Alp Albayrak (AlpLab), 2026-12-24

Uc bagimsiz sinama:
  1. Gercek E643-serbest 3-graflar uzerinde (yildiz S(n) n=7..12 ve 150 rastgele
     acgozlu maksimal E643-serbest 3-graf, n=9..15):
     Teorem 30'un tum 7 iddiasi (Iddia 1-7) ve Furedi (1984) sinirinin 0 ihlalle
     saglandigi dogrulanir.
  2. Ayrik parametre taramasi:
     - Tam tuketici (n, d, d0, h) taramasi: n in [13, 75] (K=19 -> 0 basarisizlik;
       K=18 -> n=13, d=9, d0=0, h=3 acik karsi-ornek).
     - Kritik-d0 kesin taramasi: n in [76, 200] (K=19 -> 0 basarisizlik).
  3. Asimptotik esik formulu alpha_max(C) = (2+C) / (2*(3+C)^2) icin
     kesin rasyonel hesap (C in {7/2, 13/9, 1}).
"""

from fractions import Fraction
from itertools import combinations
import math
import random


def is_e643_free(edges):
    by_union = {}
    edge_list = [frozenset(e) for e in edges]
    m = len(edge_list)
    for i in range(m):
        a = edge_list[i]
        for j in range(i + 1, m):
            b = edge_list[j]
            if a.isdisjoint(b):
                u = a | b
                if u in by_union:
                    return False, (by_union[u], (a, b))
                by_union[u] = (a, b)
    return True, None


def star_edges(n, v0=0):
    v_prime = [v for v in range(n) if v != v0]
    edges = [(v0, u, w) for u, w in combinations(v_prime, 2)]
    for i in range(0, len(v_prime) - 2, 3):
        edges.append((v_prime[i], v_prime[i + 1], v_prime[i + 2]))
    return edges


def audit_claims_on_graph(n, edges, v0=0):
    v_prime = [v for v in range(n) if v != v0]
    edge_set = {frozenset(e) for e in edges}
    L, M = set(), set()
    for u, w in combinations(v_prime, 2):
        if frozenset((v0, u, w)) in edge_set:
            L.add(frozenset((u, w)))
        else:
            M.add(frozenset((u, w)))
    F_prime = [e for e in edge_set if v0 not in e]
    d = len(M)

    mdeg = {u: sum(1 for w in v_prime if w != u and frozenset((u, w)) in M) for u in v_prime}
    H = [u for u in v_prime if 2 * mdeg[u] >= n - 5]
    R = [u for u in v_prime if 2 * mdeg[u] < n - 5]
    H_set, R_set = set(H), set(R)
    h = len(H)

    d0 = sum(1 for p in M if p.issubset(R_set))
    d2 = sum(1 for p in M if p.issubset(H_set))
    d1 = d - d0 - d2
    t = d - d0

    f0 = sum(1 for e in F_prime if len(e & H_set) == 0)
    f1 = sum(1 for e in F_prime if len(e & H_set) == 1)
    f2 = sum(1 for e in F_prime if len(e & H_set) == 2)
    f3 = sum(1 for e in F_prime if len(e & H_set) == 3)

    # Iddia 1 & 2
    for x, y in combinations(v_prime, 2):
        nbrs = [u for u in v_prime if u != x and u != y and frozenset((u, x, y)) in edge_set]
        for u1, u2 in combinations(nbrs, 2):
            assert mdeg[u1] + mdeg[u2] >= n - 5
        r_nbrs = [u for u in nbrs if u in R_set]
        assert len(r_nbrs) <= 1

    # Iddia 3 (kaba ve keskin)
    assert h * (n - 5) <= 2 * (d1 + 2 * d2)
    assert h * (n - 5) <= 4 * t
    assert h * (n - 5) <= 2 * t + h * (h - 1)

    # Iddia 4
    assert 3 * f0 <= (n - 1 - h) + d0

    # Iddia 5A & 5B
    assert 2 * f1 <= h * (n - 1 - h)
    if n >= 5:
        assert 2 * f1 <= 2 * t + 3 * h
    assert 2 * f1 <= 2 * h + 2 * d0 + h * (h - 1)

    # Iddia 6 & Furedi (1984)
    assert 2 * f2 <= h * (h - 1)
    assert 6 * f3 <= h * (h - 1) * (h - 2)
    assert 4 * f3 <= 7 * h * (h - 1)

    # Iddia 7
    assert len(L) + len(M) == math.comb(n - 1, 2)
    assert len(F_prime) == f0 + f1 + f2 + f3

    return {
        "n": n, "m": len(edge_set), "d": d, "d0": d0, "h": h,
        "S_n": math.comb(n - 1, 2) + (n - 1) // 3,
    }


def greedy_maximal_e643(n, rng):
    all_triples = [frozenset(t) for t in combinations(range(n), 3)]
    rng.shuffle(all_triples)
    chosen = []
    used_unions = set()
    for t in all_triples:
        new_unions = []
        ok = True
        for c in chosen:
            if t.isdisjoint(c):
                u = t | c
                if u in used_unions:
                    ok = False
                    break
                new_unions.append(u)
        if ok:
            chosen.append(t)
            for u in new_unions:
                used_unions.add(u)
    return [tuple(sorted(t)) for t in chosen]


def test_real_graphs():
    print("=== 1. GERCEK E643-SERBEST 3-GRAFLAR UZERINDE SINAMA ===")
    checked = 0
    for n in range(7, 13):
        edges = star_edges(n)
        ok, _ = is_e643_free(edges)
        assert ok
        res = audit_claims_on_graph(n, edges, v0=0)
        assert res["m"] == res["S_n"] and res["d"] == 0
        checked += 1
    print("  [OK] Yildiz S(n) (n=7..12): 6/6 E643-serbest ve tum 7 iddia 0 ihlal.")

    rng = random.Random(20261224)
    max_ratio = 0.0
    in_quadratic_band = 0
    for idx in range(150):
        n = 9 + (idx % 7)  # 9..15
        edges = greedy_maximal_e643(n, rng)
        ok, _ = is_e643_free(edges)
        assert ok
        deg = [0] * n
        for a, b, c in edges:
            deg[a] += 1; deg[b] += 1; deg[c] += 1
        v0 = max(range(n), key=lambda v: deg[v])
        res = audit_claims_on_graph(n, edges, v0=v0)
        checked += 1
        if res["d"] >= 2 and 19 * res["d"] <= n * n and n >= 13:
            in_quadratic_band += 1
            assert res["m"] < res["S_n"]
        if res["m"] / res["S_n"] > max_ratio:
            max_ratio = res["m"] / res["S_n"]
    print("  [OK] 150 acgozlu maksimal E643-serbest 3-graf (n=9..15): tum 7 iddia + Furedi 0 ihlal.")
    print(f"       Toplam gercek graf: {checked}, kuadratik bantta (n>=13, 19d<=n^2): {in_quadratic_band}, maks |F|/S(n)={max_ratio:.4f}")


def sweep_exhaustive(K, n_min=13, n_max=75):
    failures = []
    total = 0
    for n in range(n_min, n_max + 1):
        d_max = (n * n) // K
        nm5 = n - 5
        nm1 = n - 1
        for d in range(2, d_max + 1):
            for d0 in range(0, d + 1):
                t = d - d0
                h_cap = min(nm1, (4 * t) // nm5)
                for h in range(0, h_cap + 1):
                    hhm1 = h * (h - 1)
                    if h * nm5 > 2 * t + hhm1:
                        continue
                    total += 1
                    twoF1 = min(h * (nm1 - h), 2 * h + 2 * d0 + hhm1)
                    sixF3 = min((21 * hhm1) // 2, hhm1 * (h - 2) if h >= 2 else 0)
                    lhs = 2 * d0 + 3 * twoF1 + 3 * hhm1 + sixF3 + 5
                    if lhs > 6 * d + 2 * h:
                        failures.append((n, d, d0, h, lhs, 6 * d + 2 * h))
                        if len(failures) >= 5:
                            return total, failures
    return total, failures


def sweep_critical_d0(K, n_min=76, n_max=200):
    failures = []
    total = 0
    for n in range(n_min, n_max + 1):
        d_max = (n * n) // K
        nm5 = n - 5
        nm1 = n - 1
        for d in range(2, d_max + 1):
            h_cap = min(nm1, (4 * d) // nm5)
            for h in range(0, h_cap + 1):
                hhm1 = h * (h - 1)
                t_min1 = (h * nm5 + 3) // 4
                num2 = h * nm5 - hhm1
                t_min2 = (num2 + 1) // 2 if num2 > 0 else 0
                t_min = max(t_min1, t_min2)
                if t_min > d:
                    continue
                d0_max = d - t_min
                diff = h * (nm1 - h) - 2 * h - hhm1
                cand = {0, d0_max}
                if diff >= 0:
                    for c in (diff // 2, (diff + 1) // 2):
                        if 0 <= c <= d0_max:
                            cand.add(c)
                sixF3 = min((21 * hhm1) // 2, hhm1 * (h - 2) if h >= 2 else 0)
                for d0 in cand:
                    total += 1
                    twoF1 = min(h * (nm1 - h), 2 * h + 2 * d0 + hhm1)
                    lhs = 2 * d0 + 3 * twoF1 + 3 * hhm1 + sixF3 + 5
                    if lhs > 6 * d + 2 * h:
                        failures.append((n, d, d0, h, lhs, 6 * d + 2 * h))
                        if len(failures) >= 5:
                            return total, failures
    return total, failures


def test_asymptotic_formula():
    print("\n=== 3. ASIMPTOTIK ESIK FORMULU alpha_max(C) = (2+C) / (2*(3+C)^2) ===")
    cases = [
        ("Furedi (1984)", Fraction(7, 2)),
        ("Pikhurko-Verstraete (2009)", Fraction(13, 9)),
        ("Konjektur (C = 1)", Fraction(1, 1)),
    ]
    for name, C in cases:
        alpha_t30 = (2 + C) / (2 * (3 + C) ** 2)
        alpha_t29 = Fraction(1, 1) / (8 * (2 + C))
        ratio = float(alpha_t30 / alpha_t29)
        print(f"  {name:28s} | C={str(C):>4s} | T30={str(alpha_t30):>10s} ({float(alpha_t30):.6f})")


if __name__ == "__main__":
    test_real_graphs()
    print("\n=== 2. AYRIK PARAMETRE TARAMASI (n in [13, 200]) ===")
    tot19_ex, fail19_ex = sweep_exhaustive(19, 13, 75)
    print(f"  K=19 tam tuketici (n=13..75):    {tot19_ex:,} (n,d,d0,h) dortlusu, basarisizlik = {len(fail19_ex)}")
    assert len(fail19_ex) == 0, f"K=19 basarisizlik: {fail19_ex}"
    tot19_cr, fail19_cr = sweep_critical_d0(19, 76, 200)
    print(f"  K=19 kritik-d0 kesin (n=76..200): {tot19_cr:,} kritik nokta, basarisizlik = {len(fail19_cr)}")
    assert len(fail19_cr) == 0, f"K=19 kritik basarisizlik: {fail19_cr}"
    tot18_ex, fail18_ex = sweep_exhaustive(18, 13, 75)
    print(f"  K=18 tam tuketici (n=13..75):    basarisizlik = {len(fail18_ex)} | ilk karsi-ornek = {fail18_ex[0]}")
    assert len(fail18_ex) > 0
    test_asymptotic_formula()
    print("\n[TUM SINAMALAR BASARILI]")
