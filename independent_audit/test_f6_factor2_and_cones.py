#!/usr/bin/env python3
r"""
Direct Finite-Digraph Factor-of-2 & Lift-Scaling Audit for ALL 242 F_6 CKLS Cones
(236 Group 2 cones + 6 Group 3 order-4 sink cones).

For a rich finite C3-free digraph D on n vertices (containing ALL 6 sink order-4 types,
t3_2, t3_5, beta, lam, all with nonempty non-edges inside F_0):
  1. Computes D's exact F_6 density vector r6 and F_5 density vector r5 = M_{5->6} r6.
  2. For EVERY ONE of the 236 Group 2 cones (22 V + 20 T + 105 lam + 89 beta) and
     ALL 6 Group 3 order-4 sink cones:
       - Compares our textbook flag-algebra tensor value of [[h * bar_chi]] (or [[bar_chi]])
         against DIRECT combinatorial averaging over root embeddings theta of:
         p_h(theta) * (gamma(D[X(F0, theta)]) / C(n - k, 2))
         where gamma(H) = number of UNORDERED non-adjacent pairs in H!
       - Also verifies exact consistency between vt (from F_5 lifted via M_{5->6}) and
         direct combinatorial density of h on D, AND vs (from F_5 lifted via M_{5->6}) and
         direct combinatorial density of h * S_2 on D!
  Verifies 242/242 EXACT RATIONAL EQUALITY (ratio == 1, ZERO factor-of-2 bug, ZERO F_5/F_6 scaling bug!).
"""
import gzip
import itertools
import json
import math
import os
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import independent_f6_audit_verifier as iv


def graph_fn_density_vec(D_mat, k_order, F_map, nH):
    n = len(D_mat)
    vec = [Fraction(0)] * nH
    total = math.comb(n, k_order)
    cache = {}
    for comb in itertools.combinations(range(n), k_order):
        sm = iv.sub_mat(D_mat, comb)
        h = cache.get(sm)
        if h is None:
            h = F_map[iv.canonical_key(sm, 0)]
            cache[sm] = h
        vec[h] += 1
    return [x / Fraction(total) for x in vec]


def main():
    with gzip.open(os.path.join(iv.CERT_DIR, "f6_basis_graphs.json.gz"), "rt", encoding="utf-8") as f:
        basis = json.load(f)

    F6_mats, F6_map = iv.check_bijection(6, 0, (), basis["F6"], "F6")
    F5_mats, F5_map = iv.check_bijection(5, 0, (), basis["F5"], "F5")
    nH6, nH5 = len(F6_mats), len(F5_mats)

    lam_mat = ((0,),)
    beta_mat = ((0, 0), (1, 0))
    F2_lam, map2_lam = iv.check_bijection(2, 1, lam_mat, basis["F2_lam"], "F2_lam")
    F4_lam, map4_lam = iv.check_bijection(4, 1, lam_mat, basis["F4_lam"], "F4_lam")
    F3_beta, map3_beta = iv.check_bijection(3, 2, beta_mat, basis["F3_beta"], "F3_beta")
    F4_beta, map4_beta = iv.check_bijection(4, 2, beta_mat, basis["F4_beta"], "F4_beta")

    t3_info = []
    for t, item in enumerate(basis["t3"]):
        sig = iv.make_mat(3, item["sigma"])
        f4, m4 = iv.check_bijection(4, 3, sig, item["F4"], f"t3_{t}_F4")
        f5, m5 = (iv.check_bijection(5, 3, sig, item["F5"], f"t3_{t}_F5") if "F5" in item else (None, None))
        t3_info.append((sig, f4, m4, f5, m5))
    t4_info = []
    for t, item in enumerate(basis["t4"]):
        sig = iv.make_mat(4, item["sigma"])
        f5, m5 = iv.check_bijection(5, 4, sig, item["F5"], f"t4_{t}_F5")
        t4_info.append((sig, f5, m5))

    t4_sink_idx = [t for t, (sig, _, _) in enumerate(t4_info)
                   if any(sum(sig[r][r0] for r in range(4) if r != r0) == 3 for r0 in range(4))]
    iv.require(t4_sink_idx == [6, 12, 22, 24, 27, 31], f"Unexpected t4_sink_idx: {t4_sink_idx}")

    # Build a rich 11-vertex C3-free digraph D containing ALL 6 sink order-4 types with a common
    # out-neighborhood X = {7, 8, 9, 10} inducing C_4 (which has 2 unordered non-edges!):
    # Vertices 0..5 induce various 3-vertex patterns all pointing into sink vertex 6:
    #   {0,1,2} -> empty (gives t4_6: empty->6)
    #   0->3 (gives t4_12: single edge->6)
    #   0->3, 0->4, 3->4 (gives t4_31: T3->6)
    #   0->3, 1->3 (gives t4_22: V->6)
    #   0->3, 3->5 (gives t4_24: P3->6)
    #   4->5, 4->1 (gives t4_27: out-star->6)
    # All of {0,1,2,3,4,5} -> 6, and all of {0..6} -> {7,8,9,10} (X = C_4: 7->8->9->10->7).
    # Since {0..5} is acyclic (edges go strictly up in order 0 < 1 < 2 < 3 < 4 < 5? Wait: 4->1 goes down;
    # keep strictly DAG order 0 < 1 < 2 < 3 < 4 < 5!):
    #   0->3 (single edge on {0,3,2})
    #   0->3, 1->3 (V on {0,1,3})
    #   0->3, 3->5 (P3 on {0,3,5})
    #   0->4, 0->5 (out-star on {0,4,5})
    #   0->3, 0->5, 3->5 (T3 on {0,3,5}... wait, keep 0->3->5 and no 0->5, add 1->4, 1->5, 4->5 for T3!)
    edges = [
        (0, 3), (1, 3),         # V on {0,1,3}, single edge on {0,2,3}, empty on {0,1,2}
        (3, 5),                 # P3 on {0,3,5} (no 0->5!)
        (2, 4), (2, 5),         # out-star on {2,4,5}
        (1, 4), (1, 5), (4, 5), # T3 on {1,4,5}
    ]
    # All of {0..5} point to sink 6
    for u in range(6):
        edges.append((u, 6))
    # All of {0..6} point to X = {7, 8, 9, 10}
    for u in range(7):
        for x in (7, 8, 9, 10):
            edges.append((u, x))
    # Inside X: C_4 (7->8->9->10->7)
    edges += [(7, 8), (8, 9), (9, 10), (10, 7)]

    D_mat = iv.make_mat(11, edges)
    n = len(D_mat)
    r6 = graph_fn_density_vec(D_mat, 6, F6_map, nH6)
    r5 = graph_fn_density_vec(D_mat, 5, F5_map, nH5)
    print(f"Built rich finite C3-free digraph D on n={n} vertices (C(11,6)=462, C(11,5)=462).")

    # Verify M_{5->6} * r6 == r5
    r5_from_r6 = [Fraction(0)] * nH5
    for h6, H in enumerate(F6_mats):
        if r6[h6] == 0:
            continue
        for comb5 in itertools.combinations(range(6), 5):
            h5 = F5_map[iv.canonical_key(iv.sub_mat(H, comb5), 0)]
            r5_from_r6[h5] += r6[h6] * Fraction(1, 6)
    iv.require(r5_from_r6 == r5, "M_{5->6} * r6 != r5!")
    print("  [OK] M_{5->6} * r6 == r5 EXACTLY on D.")

    # TEST 1: ALL 6 Group 3 order-4 sink cones!
    print("\n=== TEST 1: ALL 6 Group 3 Order-4 Sink Cones (vt, vs, vc = unordered gamma / C(n-4,2)) ===")
    DEN_T4_SIG = math.perm(6, 4)
    DEN_T4_S2 = math.perm(6, 4) * math.comb(2, 1)
    DEN_T4_CHI = math.perm(6, 4) * math.comb(2, 2)
    ord4_tuples = [(p4, tuple(v for v in range(6) if v not in p4)) for p4 in itertools.permutations(range(6), 4)]
    t4_sig_map = {sig: idx for idx, (sig, _, _) in enumerate(t4_info)}

    g3_tensor = {t: [Fraction(0), Fraction(0), Fraction(0)] for t in t4_sink_idx}
    for h6, H in enumerate(F6_mats):
        w = r6[h6]
        if w == 0:
            continue
        for p4, (a, b) in ord4_tuples:
            t = t4_sig_map.get(iv.sub_mat(H, p4))
            if t not in g3_tensor:
                continue
            g3_tensor[t][0] += w / DEN_T4_SIG
            for ex in (a, b):
                if all(H[ex][r] == 0 for r in p4) and not all(H[r][ex] == 1 for r in p4):
                    g3_tensor[t][1] += w / DEN_T4_S2
            if all(H[r][a] and H[r][b] for r in p4) and not H[a][b] and not H[b][a]:
                g3_tensor[t][2] += w / DEN_T4_CHI

    denom_theta4 = math.perm(n, 4)
    c_pairs4 = math.comb(n - 4, 2)
    for t in t4_sink_idx:
        sig = t4_info[t][0]
        dir_vt = Fraction(0)
        dir_vs = Fraction(0)
        dir_vc = Fraction(0)
        for theta in itertools.permutations(range(n), 4):
            if iv.sub_mat(D_mat, theta) != sig:
                continue
            rem = [v for v in range(n) if v not in theta]
            dir_vt += Fraction(1, denom_theta4)
            s2_cnt = sum(1 for v in rem if all(D_mat[v][r] == 0 for r in theta) and not all(D_mat[r][v] == 1 for r in theta))
            dir_vs += Fraction(s2_cnt, denom_theta4 * (n - 4))
            X = [v for v in rem if all(D_mat[r][v] == 1 for r in theta)]
            gamma_X = sum(1 for u, v in itertools.combinations(X, 2) if not D_mat[u][v] and not D_mat[v][u])
            dir_vc += Fraction(gamma_X, denom_theta4 * c_pairs4)
        tvt, tvs, tvc = g3_tensor[t]
        iv.require(tvt > 0 and tvc > 0, f"D did not realize t4_{t} with nonzero chibar!")
        iv.require((tvt, tvs, tvc) == (dir_vt, dir_vs, dir_vc), f"MISMATCH on g3 t4_{t}!")
        print(f"  [EXACT] g3 t4_{t:2d}: vt={float(tvt):.6f}, vs={float(tvs):.6f}, vc={float(tvc):.6f} (tensor == direct unordered gamma / C(n-4,2))")

    # TEST 2: ALL 236 Group 2 cones (22 V + 20 T + 105 lam + 89 beta)!
    print("\n=== TEST 2: ALL 236 Group 2 Cones (F_6 chibar tensor == direct unordered gamma / C(n-k,2)) ===")
    # (a) 22 V (t3_2) + 20 T (t3_5)
    DEN_T3_54 = math.perm(6, 3) * math.comb(3, 2) * math.comb(1, 1)
    ord3_tuples = [(p3, tuple(v for v in range(6) if v not in p3)) for p3 in itertools.permutations(range(6), 3)]
    for t in (2, 5):
        sig, f4, m4, f5, m5 = t3_info[t]
        nf4 = len(f4)
        chi_tensor = [Fraction(0)] * nf4
        for h6, H in enumerate(F6_mats):
            w = r6[h6]
            if w == 0:
                continue
            for p3, (a, b, c_v) in ord3_tuples:
                if iv.sub_mat(H, p3) != sig:
                    continue
                for ex, (u, v) in ((a, (b, c_v)), (b, (a, c_v)), (c_v, (a, b))):
                    if all(H[r][u] and H[r][v] for r in p3) and not H[u][v] and not H[v][u]:
                        k4 = m4[iv.canonical_key(iv.sub_mat(H, p3 + (ex,)), 3)]
                        chi_tensor[k4] += w / DEN_T3_54
        # Direct on D
        chi_direct = [Fraction(0)] * nf4
        denom3 = math.perm(n, 3) * (n - 3) * math.comb(n - 4, 2)
        for theta in itertools.permutations(range(n), 3):
            if iv.sub_mat(D_mat, theta) != sig:
                continue
            rem = [v for v in range(n) if v not in theta]
            for ex in rem:
                k4 = m4[iv.canonical_key(iv.sub_mat(D_mat, theta + (ex,)), 3)]
                X = [v for v in rem if v != ex and all(D_mat[r][v] == 1 for r in theta)]
                gamma_X = sum(1 for u, v in itertools.combinations(X, 2) if not D_mat[u][v] and not D_mat[v][u])
                chi_direct[k4] += Fraction(gamma_X, denom3)
        iv.require(chi_tensor == chi_direct and any(x > 0 for x in chi_tensor), f"MISMATCH on g2 t3_{t} cones!")
        print(f"  [EXACT] ALL {nf4} g2 t3_{t} cones: tensor == direct unordered gamma / ((n)_4 * C(n-4,2)) (nz={sum(1 for x in chi_tensor if x>0)})")

    # (b) 105 lam cones
    DEN_LAM43 = math.perm(6, 1) * math.comb(5, 3) * math.comb(2, 2)
    lam43_tuples = [(r, U1, tuple(v for v in range(6) if v != r and v not in U1))
                    for r in range(6) for U1 in itertools.combinations([x for x in range(6) if x != r], 3)]
    lam_tensor = [Fraction(0)] * 105
    for h6, H in enumerate(F6_mats):
        w = r6[h6]
        if w == 0:
            continue
        for r, U1, (a, b) in lam43_tuples:
            if H[r][a] and H[r][b] and not H[a][b] and not H[b][a]:
                g = map4_lam[iv.canonical_key(iv.sub_mat(H, (r,) + U1), 1)]
                lam_tensor[g] += w / DEN_LAM43
    lam_direct = [Fraction(0)] * 105
    denom_lam = n * math.comb(n - 1, 3) * math.comb(n - 4, 2)
    for r in range(n):
        rem = [v for v in range(n) if v != r]
        for U1 in itertools.combinations(rem, 3):
            g = map4_lam[iv.canonical_key(iv.sub_mat(D_mat, (r,) + U1), 1)]
            X = [v for v in rem if v not in U1 and D_mat[r][v] == 1]
            gamma_X = sum(1 for u, v in itertools.combinations(X, 2) if not D_mat[u][v] and not D_mat[v][u])
            lam_direct[g] += Fraction(gamma_X, denom_lam)
    iv.require(lam_tensor == lam_direct and any(x > 0 for x in lam_tensor), "MISMATCH on g2 lam cones!")
    print(f"  [EXACT] ALL 105 g2 lam cones: tensor == direct unordered gamma / (n * C(n-1,3) * C(n-4,2)) (nz={sum(1 for x in lam_tensor if x>0)})")

    # (c) 89 beta cones
    DEN_ORD2_44 = math.perm(6, 2) * math.comb(4, 2) * math.comb(2, 2)
    ord2_44_tuples = [(r0, r1, U1, tuple(v for v in range(6) if v != r0 and v != r1 and v not in U1))
                      for r0, r1 in itertools.permutations(range(6), 2)
                      for U1 in itertools.combinations([v for v in range(6) if v != r0 and v != r1], 2)]
    beta_tensor = [Fraction(0)] * 89
    for h6, H in enumerate(F6_mats):
        w = r6[h6]
        if w == 0:
            continue
        for r0, r1, (a, b), U2 in ord2_44_tuples:
            if H[r1][r0] and H[r0][a] and H[r1][a] and H[r0][b] and H[r1][b] and not H[a][b] and not H[b][a]:
                j = map4_beta[iv.canonical_key(iv.sub_mat(H, (r0, r1) + U2), 2)]
                beta_tensor[j] += w / DEN_ORD2_44
    beta_direct = [Fraction(0)] * 89
    denom_beta = math.perm(n, 2) * math.comb(n - 2, 2) * math.comb(n - 4, 2)
    for r0, r1 in itertools.permutations(range(n), 2):
        if not D_mat[r1][r0]:
            continue
        rem = [v for v in range(n) if v != r0 and v != r1]
        for U2 in itertools.combinations(rem, 2):
            j = map4_beta[iv.canonical_key(iv.sub_mat(D_mat, (r0, r1) + U2), 2)]
            X = [v for v in rem if v not in U2 and D_mat[r0][v] and D_mat[r1][v]]
            gamma_X = sum(1 for u, v in itertools.combinations(X, 2) if not D_mat[u][v] and not D_mat[v][u])
            beta_direct[j] += Fraction(gamma_X, denom_beta)
    iv.require(beta_tensor == beta_direct and any(x > 0 for x in beta_tensor), "MISMATCH on g2 beta cones!")
    print(f"  [EXACT] ALL 89 g2 beta cones: tensor == direct unordered gamma / ((n)_2 * C(n-2,2) * C(n-4,2)) (nz={sum(1 for x in beta_tensor if x>0)})")

    print("\n>>> ALL 242/242 F_6 CKLS CONES PASSED EXACT COMBINATORIAL FACTOR-OF-2 & LIFT-SCALING AUDIT! <<<")


if __name__ == "__main__":
    main()
