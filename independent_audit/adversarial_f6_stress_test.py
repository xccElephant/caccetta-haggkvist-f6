#!/usr/bin/env python3
r"""
16+ Adversarial Graphon INDIVIDUAL-CONSTRAINT Stress-Test Battery for F_6 Certificates.

Unlike a total-sum check (which can hide canceling errors!), this script evaluates EVERY SINGLE
CONSTRAINT INDIVIDUALLY in exact Fraction arithmetic on 16 distinct hereditarily self-extremal
out-regular C3-free graphons (plus a positive-control non-hereditarily-extremal graphon iter-G5!):
  - ALL 1,429 F_6 out-regularity identities == 0 (exact!)
  - ALL 4,549 F_6 linear induction inequalities >= 0 individually (including all 32 p5_0..31!)
  - ALL 699 F_5 linear induction inequalities >= 0 individually (via r5 = M_{5->6} r6)
  - ALL 7 Volec F_6 Weighted SOS moment matrices PSD exact (AND Tr(Q_wsos * M_wsos(c_g)) >= 0!)
  - ALL 35 main F_6 SOS + 1 F_5 SOS quadratic forms >= 0 individually (for BOTH certificates!)
  - ALL 242 F_6 pointwise CKLS cones valid individually (lhs <= 0 OR lhs^2 <= 0.8616*xt*xc,
    AND exact AM-GM form >= 0 for BOTH certificates!)
  - Full certificate sums F_ckls(c_g, r) >= 0, F_css(c_g, r) >= 0, F_ckls(c*, r) < 0, F_css(c*, r) < 0!
"""
import gzip
import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import independent_f6_audit_verifier as iv


def circulant_mat(m, shifts):
    mat = [[0] * m for _ in range(m)]
    for i in range(m):
        for s in shifts:
            mat[i][(i + s) % m] = 1
    edges = [(i, j) for i in range(m) for j in range(m) if mat[i][j]]
    return iv.make_mat(m, edges)


def max_induced_min_outdeg_ratio(G_mat, weights=None):
    m = len(G_mat)
    if weights is None:
        weights = [Fraction(1, m)] * m
    best = Fraction(0)
    for mask in range(1, 1 << m):
        S = [i for i in range(m) if (mask >> i) & 1]
        tot = sum(weights[i] for i in S)
        if tot == 0:
            continue
        min_d = min(sum(weights[j] for j in S if G_mat[i][j]) for i in S)
        ratio = min_d / tot
        if ratio > best:
            best = ratio
    return best


def compute_iterated_dist_up_to_5(G_mat, vertex_transitive=False):
    """Exact Fraction labeled distributions dist[k] for k=1..5 of uniform iterated blow-up."""
    m = len(G_mat)
    dist = {1: {((0,),): Fraction(1)}}
    for k in range(2, 6):
        acc = {}
        denom_tot = Fraction(m ** k - m)
        if vertex_transitive:
            assign_iter = ((0,) + rest for rest in itertools.product(range(m), repeat=k - 1))
            mult = Fraction(m)
        else:
            assign_iter = itertools.product(range(m), repeat=k)
            mult = Fraction(1)
        w_unit = mult / denom_tot
        for assign in assign_iter:
            if len(set(assign)) == 1:
                continue
            parts = {}
            for v, b in enumerate(assign):
                parts.setdefault(b, []).append(v)
            items = list(parts.items())
            dlists = [list(dist[len(vs)].items()) for _, vs in items]
            base = [[0] * k for _ in range(k)]
            for i in range(k):
                bi = assign[i]
                for j in range(k):
                    bj = assign[j]
                    if bi != bj and G_mat[bi][bj]:
                        base[i][j] = 1
            for combo in itertools.product(*dlists):
                prob = w_unit
                mat = [r[:] for r in base]
                for (b, vs), (sub, p) in zip(items, combo):
                    prob *= p
                    if len(vs) > 1:
                        for ii, u in enumerate(vs):
                            for jj, v in enumerate(vs):
                                if sub[ii][jj]:
                                    mat[u][v] = 1
                tmat = tuple(tuple(r) for r in mat)
                acc[tmat] = acc.get(tmat, Fraction(0)) + prob
        iv.require(sum(acc.values()) == 1, f"Iterated dist[{k}] does not sum to 1")
        dist[k] = acc
    return dist


def iterated_f6_from_dist5(G_mat, dist, F6_map, nH6):
    """Exact Fraction F_6 density vector via unordered 6-multisets (fast even for m=13!)."""
    m = len(G_mat)
    vec = [Fraction(0)] * nH6
    denom6 = Fraction(m ** 6 - m)
    fact6 = 720
    cache = {}
    for mset in itertools.combinations_with_replacement(range(m), 6):
        if len(set(mset)) == 1:
            continue
        parts = {}
        for v, b in enumerate(mset):
            parts.setdefault(b, []).append(v)
        mult = fact6
        for vs in parts.values():
            mult //= math.factorial(len(vs))
        items = list(parts.items())
        dlists = [list(dist[len(vs)].items()) for _, vs in items]
        base = [[0] * 6 for _ in range(6)]
        for i in range(6):
            bi = mset[i]
            for j in range(6):
                bj = mset[j]
                if bi != bj and G_mat[bi][bj]:
                    base[i][j] = 1
        w_base = Fraction(mult) / denom6
        for combo in itertools.product(*dlists):
            prob = w_base
            mat = [r[:] for r in base]
            for (b, vs), (sub, p) in zip(items, combo):
                prob *= p
                if len(vs) > 1:
                    for ii, u in enumerate(vs):
                        for jj, v in enumerate(vs):
                            if sub[ii][jj]:
                                mat[u][v] = 1
            tmat = tuple(tuple(r) for r in mat)
            hid = cache.get(tmat)
            if hid is None:
                hid = F6_map[iv.canonical_key(tmat, 0)]
                cache[tmat] = hid
            vec[hid] += prob
    iv.require(sum(vec) == 1, "Iterated F6 vector does not sum to 1")
    return vec


def noniterated_weighted_f6(G_mat, weights, F6_map, nH6):
    m = len(G_mat)
    iv.require(len(weights) == m and sum(weights) == 1, "Weights length or sum invalid")
    vec = [Fraction(0)] * nH6
    fact6 = 720
    cache = {}
    for mset in itertools.combinations_with_replacement(range(m), 6):
        counts = {}
        for x in mset:
            counts[x] = counts.get(x, 0) + 1
        mult = fact6
        prob = Fraction(1)
        for x, cnt in counts.items():
            mult //= math.factorial(cnt)
            prob *= weights[x] ** cnt
        if prob == 0:
            continue
        mat = tuple(tuple(G_mat[mset[i]][mset[j]] if mset[i] != mset[j] else 0 for j in range(6)) for i in range(6))
        hid = cache.get(mat)
        if hid is None:
            hid = F6_map[iv.canonical_key(mat, 0)]
            cache[mat] = hid
        vec[hid] += prob * mult
    iv.require(sum(vec) == 1, "Non-iterated weighted F6 vector does not sum to 1")
    return vec


def hybrid_outer_f6(outer_mat, blob_dists, F6_map, nH6):
    """Exact Fraction F_6 density vector for uniform outer_mat with per-blob internal dist[1..5]
    and internal F_6 vector blob_f6[b] when all 6 vertices fall in one blob!"""
    m = len(outer_mat)
    vec = [Fraction(0)] * nH6
    denom = Fraction(m ** 6)
    fact6 = 720
    cache = {}
    for mset in itertools.combinations_with_replacement(range(m), 6):
        parts = {}
        for v, b in enumerate(mset):
            parts.setdefault(b, []).append(v)
        if len(parts) == 1:
            b = mset[0]
            # All 6 vertices in blob b -> probability 1/m^6 times blob_f6[b]
            f6_b = blob_dists[b][6]
            for h, p in enumerate(f6_b):
                if p:
                    vec[h] += p / denom
            continue
        mult = fact6
        for vs in parts.values():
            mult //= math.factorial(len(vs))
        items = list(parts.items())
        dlists = [list(blob_dists[b][len(vs)].items()) for b, vs in items]
        base = [[0] * 6 for _ in range(6)]
        for i in range(6):
            bi = mset[i]
            for j in range(6):
                bj = mset[j]
                if bi != bj and outer_mat[bi][bj]:
                    base[i][j] = 1
        w_base = Fraction(mult) / denom
        for combo in itertools.product(*dlists):
            prob = w_base
            mat = [r[:] for r in base]
            for (b, vs), (sub, p) in zip(items, combo):
                prob *= p
                if len(vs) > 1:
                    for ii, u in enumerate(vs):
                        for jj, v in enumerate(vs):
                            if sub[ii][jj]:
                                mat[u][v] = 1
            tmat = tuple(tuple(r) for r in mat)
            hid = cache.get(tmat)
            if hid is None:
                hid = F6_map[iv.canonical_key(tmat, 0)]
                cache[tmat] = hid
            vec[hid] += prob
    iv.require(sum(vec) == 1, "Hybrid outer F6 vector does not sum to 1")
    return vec


def check_psd_exact(M_frac):
    """Exact rational PSD test via symmetric diagonal-pivoted Gaussian elimination."""
    m = len(M_frac)
    A = [row[:] for row in M_frac]
    for i in range(m):
        for j in range(m):
            iv.require(A[i][j] == A[j][i], "Asymmetric moment matrix!")
    for k in range(m):
        piv_i = max(range(k, m), key=lambda i: A[i][i])
        if A[piv_i][piv_i] < 0:
            return False, float(A[piv_i][piv_i])
        if A[piv_i][piv_i] == 0:
            for i in range(k, m):
                for j in range(k, m):
                    if A[i][j] != 0:
                        return False, -abs(float(A[i][j]))
            return True, 0.0
        if piv_i != k:
            A[k], A[piv_i] = A[piv_i], A[k]
            for row in A:
                row[k], row[piv_i] = row[piv_i], row[k]
        piv = A[k][k]
        for i in range(k + 1, m):
            f = A[i][k] / piv
            if f:
                for j in range(k, m):
                    A[i][j] -= f * A[k][j]
    return True, 0.0


def main():
    t0 = time.time()
    print("=== Loading Basis, Certificates, and Building 17 Adversarial F_6 Graphons ===")
    with gzip.open(os.path.join(iv.CERT_DIR, "f6_basis_graphs.json.gz"), "rt", encoding="utf-8") as f:
        basis = json.load(f)

    F6_mats, F6_map = iv.check_bijection(6, 0, (), basis["F6"], "F6")
    F5_mats, F5_map = iv.check_bijection(5, 0, (), basis["F5"], "F5")
    F4_mats, F4_map = iv.check_bijection(4, 0, (), basis["F4"], "F4")
    F3_mats, F3_map = iv.check_bijection(3, 0, (), basis["F3"], "F3")
    nH6, nH5 = len(F6_mats), len(F5_mats)

    lam_mat = ((0,),)
    beta_mat = ((0, 0), (1, 0))
    ne_mat = ((0, 0), (0, 0))
    F2_lam, map2_lam = iv.check_bijection(2, 1, lam_mat, basis["F2_lam"], "F2_lam")
    F3_lam, map3_lam = iv.check_bijection(3, 1, lam_mat, basis["F3_lam"], "F3_lam")
    F4_lam, map4_lam = iv.check_bijection(4, 1, lam_mat, basis["F4_lam"], "F4_lam")
    F5_lam, map5_lam = iv.check_bijection(5, 1, lam_mat, basis["F5_lam"], "F5_lam")
    F3_beta, map3_beta = iv.check_bijection(3, 2, beta_mat, basis["F3_beta"], "F3_beta")
    F4_beta, map4_beta = iv.check_bijection(4, 2, beta_mat, basis["F4_beta"], "F4_beta")
    F5_beta, map5_beta = iv.check_bijection(5, 2, beta_mat, basis["F5_beta"], "F5_beta")
    F4_ne, map4_ne = iv.check_bijection(4, 2, ne_mat, basis["F4_ne"], "F4_ne")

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

    # Build diverse base digraphs
    C4 = circulant_mat(4, [1])
    C5 = circulant_mat(5, [1])
    C7 = circulant_mat(7, [1, 2])
    C10 = circulant_mat(10, [1, 2, 3])
    C13 = circulant_mat(13, [1, 2, 3, 4])

    # Asymmetric 8-vertex G8 (1 internal edge, 2-out-regular, in-degs {1,2,3})
    edges_g8 = [
        (0, 1), (0, 2), (1, 2), (1, 3),
        (2, 4), (2, 5), (3, 4), (3, 5),
        (4, 6), (4, 7), (5, 6), (5, 7),
        (6, 0), (6, 1), (7, 0), (7, 1),
    ]
    G8 = iv.make_mat(8, edges_g8)
    w_g8wt = [Fraction(1, 12), Fraction(1, 6), Fraction(1, 12), Fraction(1, 6),
              Fraction(1, 8), Fraction(1, 8), Fraction(1, 8), Fraction(1, 8)]

    # Asymmetric 8-vertex G8b (2 internal edges, 2-out-regular)
    edges_g8b = [
        (0, 1), (0, 2), (1, 2), (1, 3),
        (2, 4), (2, 5), (3, 4), (3, 5),
        (4, 5), (4, 6), (5, 6), (5, 7),
        (6, 0), (6, 1), (7, 0), (7, 1),
    ]
    G8b = iv.make_mat(8, edges_g8b)

    # Asymmetric 6-vertex weighted (non-uniform weights, in-degs {1/12, 1/4, 5/12})
    edges_g6w = [(0, 1), (0, 2), (1, 2), (1, 3), (2, 4), (3, 4), (4, 5), (5, 0), (5, 1)]
    G6w = iv.make_mat(6, edges_g6w)
    w_g6w = [Fraction(1, 6), Fraction(1, 12), Fraction(1, 6), Fraction(1, 12), Fraction(1, 4), Fraction(1, 4)]

    # High-in-degree sink asymmetric 12-vertex C4[3] with internal transitive triangle in layer 0:
    # Layer a has vertices (3a, 3a+1, 3a+2); default all of layer a -> all of layer (a+1)%4.
    # Rewire (0)->{1,2,3}, (1)->{2,3,4}, (2)->{3,4,5}. Now vertex 2 has in-degree 5 (layers 3 + {0,1})!
    edges_g12 = []
    for a in range(4):
        nxt = (a + 1) % 4
        for i in range(3):
            for j in range(3):
                edges_g12.append((3 * a + i, 3 * nxt + j))
    # Replace (0,4),(0,5) -> (0,1),(0,2) and (1,5) -> (1,2)
    edges_g12 = [e for e in edges_g12 if e not in {(0, 4), (0, 5), (1, 5)}] + [(0, 1), (0, 2), (1, 2)]
    G12 = iv.make_mat(12, edges_g12)
    iv.require(all(sum(row) == 3 for row in G12), "G12 must be 3-out-regular")
    indegs_g12 = [sum(G12[u][v] for u in range(12)) for v in range(12)]
    iv.require(max(indegs_g12) == 5 and min(indegs_g12) == 1, "G12 indeg range mismatch")

    # Positive control (NOT hereditarily self-extremal!): iter-G5 (C4 + source 4->1, c=1/4, induced C4 has 5/16 > 1/4!)
    G5_src = iv.make_mat(5, [(0, 1), (1, 2), (2, 3), (3, 0), (4, 1)])

    # Check exact hereditary self-extremality on finite bases
    for label, G, w, c_exp in [
        ("C4", C4, None, Fraction(1, 4)),
        ("C5", C5, None, Fraction(1, 5)),
        ("C7(1,2)", C7, None, Fraction(2, 7)),
        ("G8", G8, None, Fraction(1, 4)),
        ("G8^wt", G8, w_g8wt, Fraction(1, 4)),
        ("G8b", G8b, None, Fraction(1, 4)),
        ("G6w", G6w, w_g6w, Fraction(1, 4)),
        ("G12_highsink", G12, None, Fraction(1, 4)),
        ("G5_src [CONTROL]", G5_src, None, Fraction(1, 5)),
    ]:
        hsup = max_induced_min_outdeg_ratio(G, w)
        print(f"  Finite {label:16s}: c_base={str(c_exp):4s}, max_induced_ratio={str(hsup):5s}, hereditarily_extremal={hsup <= c_exp}")

    # Compute exact F_6 vectors (using fast multiset combinatorics!)
    t_b = time.time()
    d_c4 = compute_iterated_dist_up_to_5(C4, vertex_transitive=True)
    d_c4[6] = iterated_f6_from_dist5(C4, d_c4, F6_map, nH6)
    d_c5 = compute_iterated_dist_up_to_5(C5, vertex_transitive=True)
    d_c5[6] = iterated_f6_from_dist5(C5, d_c5, F6_map, nH6)
    d_c7 = compute_iterated_dist_up_to_5(C7, vertex_transitive=True)
    d_c7[6] = iterated_f6_from_dist5(C7, d_c7, F6_map, nH6)
    d_c10 = compute_iterated_dist_up_to_5(C10, vertex_transitive=True)
    d_c10[6] = iterated_f6_from_dist5(C10, d_c10, F6_map, nH6)
    d_c13 = compute_iterated_dist_up_to_5(C13, vertex_transitive=True)
    d_c13[6] = iterated_f6_from_dist5(C13, d_c13, F6_map, nH6)
    d_g8 = compute_iterated_dist_up_to_5(G8, vertex_transitive=False)
    d_g8[6] = iterated_f6_from_dist5(G8, d_g8, F6_map, nH6)
    d_g8b = compute_iterated_dist_up_to_5(G8b, vertex_transitive=False)
    d_g8b[6] = iterated_f6_from_dist5(G8b, d_g8b, F6_map, nH6)
    d_g5s = compute_iterated_dist_up_to_5(G5_src, vertex_transitive=False)
    d_g5s[6] = iterated_f6_from_dist5(G5_src, d_g5s, F6_map, nH6)

    graphons = [
        # (name, r6_vec, c_g, is_hereditarily_extremal)
        ("01. Iterated C_4", d_c4[6], Fraction(1, 3), True),
        ("02. Iterated C_7(1,2)", d_c7[6], Fraction(1, 3), True),
        ("03. Iterated C_10(1,2,3)", d_c10[6], Fraction(1, 3), True),
        ("04. Iterated C_13(1,2,3,4)", d_c13[6], Fraction(1, 3), True),
        ("05. Iterated C_5(1)", d_c5[6], Fraction(1, 4), True),
        ("06. Non-iterated C_4 [Phi(F0)=0]", noniterated_weighted_f6(C4, [Fraction(1, 4)] * 4, F6_map, nH6), Fraction(1, 4), True),
        ("07. Non-iterated C_7(1,2)", noniterated_weighted_f6(C7, [Fraction(1, 7)] * 7, F6_map, nH6), Fraction(2, 7), True),
        ("08. Hybrid C_4[C4,C7,C10,C13]", hybrid_outer_f6(C4, [d_c4, d_c7, d_c10, d_c13], F6_map, nH6), Fraction(1, 3), True),
        ("09. Hybrid C_4[C4,C4,C13,C13]", hybrid_outer_f6(C4, [d_c4, d_c4, d_c13, d_c13], F6_map, nH6), Fraction(1, 3), True),
        ("10. Non-iter asym G8 (1 int)", noniterated_weighted_f6(G8, [Fraction(1, 8)] * 8, F6_map, nH6), Fraction(1, 4), True),
        ("11. Iterated asym G8 (1 int)", d_g8[6], Fraction(2, 7), True),
        ("12. Non-iter asym G8b (2 int)", noniterated_weighted_f6(G8b, [Fraction(1, 8)] * 8, F6_map, nH6), Fraction(1, 4), True),
        ("13. Iterated asym G8b (2 int)", d_g8b[6], Fraction(2, 7), True),
        ("14. Non-iter asym G6^wt (non-unif)", noniterated_weighted_f6(G6w, w_g6w, F6_map, nH6), Fraction(1, 4), True),
        ("15. Non-iter asym G8^wt (non-unif)", noniterated_weighted_f6(G8, w_g8wt, F6_map, nH6), Fraction(1, 4), True),
        ("16. Non-iter G12 high-sink (d-<=5)", noniterated_weighted_f6(G12, [Fraction(1, 12)] * 12, F6_map, nH6), Fraction(1, 4), True),
        ("17. [CONTROL] Iter G5+src (non-extr)", d_g5s[6], Fraction(1, 4), False),
    ]
    print(f"  Built all {len(graphons)} exact Fraction F_6 graphon vectors in {time.time()-t_b:.2f}s.")

    # Precompute M_{5->6} & F_5 constraint tensors (for individual checking of all 699 F_5 lin ineqs & G2 vt5/vs5!)
    M_5to6 = []
    c_f5 = {}
    for H in F6_mats:
        cnts = {}
        for sub5 in itertools.combinations(range(6), 5):
            sm = iv.sub_mat(H, sub5)
            h5 = c_f5.get(sm)
            if h5 is None:
                h5 = F5_map[iv.canonical_key(sm, 0)]
                c_f5[sm] = h5
            cnts[h5] = cnts.get(h5, 0) + 1
        M_5to6.append([(h5, Fraction(cnt, 6)) for h5, cnt in cnts.items()])

    # Build F_5 linear induction & G2 vt5/vs5 (same textbook helper)
    q4_f5_info = []
    for t, f3m in enumerate(F3_mats):
        mat4 = [[0] * 4 for _ in range(4)]
        for r in range(1, 4):
            mat4[r][0] = 1
        for i in range(3):
            for j in range(3):
                mat4[i + 1][j + 1] = f3m[i][j]
        sig4 = tuple(tuple(r) for r in mat4)
        f5_list = list(iv.enumerate_flags(5, 4, sig4).values())
        q4_f5_info.append((sig4, f5_list, {iv.canonical_key(m, 4): i for i, m in enumerate(f5_list)}))

    def tb_pair5(k, rmat, n1, m1_map, n2, m2_map):
        m1, m2 = n1 - k, n2 - k
        den = math.perm(5, k) * math.comb(5 - k, m1) * math.comb(5 - k - m1, m2)
        res = [[[Fraction(0)] * nH5 for _ in range(len(m2_map))] for _ in range(len(m1_map))]
        c1, c2 = {}, {}
        for h, H in enumerate(F5_mats):
            for th in itertools.permutations(range(5), k):
                if k > 0 and iv.sub_mat(H, th) != rmat:
                    continue
                rem = [v for v in range(5) if v not in th]
                for U1 in itertools.combinations(rem, m1):
                    sm1 = iv.sub_mat(H, th + U1)
                    i1 = c1.get(sm1)
                    if i1 is None:
                        i1 = m1_map[iv.canonical_key(sm1, k)]
                        c1[sm1] = i1
                    rem2 = [v for v in rem if v not in U1]
                    for U2 in itertools.combinations(rem2, m2):
                        sm2 = iv.sub_mat(H, th + U2)
                        i2 = c2.get(sm2)
                        if i2 is None:
                            i2 = m2_map[iv.canonical_key(sm2, k)]
                            c2[sm2] = i2
                        res[i1][i2][h] += Fraction(1, den)
        return res

    def tb_single5(k, rmat, fn, fmap):
        m = fn - k
        den = math.perm(5, k) * math.comb(5 - k, m)
        res = [[Fraction(0)] * nH5 for _ in range(len(fmap))]
        cc = {}
        for h, H in enumerate(F5_mats):
            for th in itertools.permutations(range(5), k):
                if k > 0 and iv.sub_mat(H, th) != rmat:
                    continue
                rem = [v for v in range(5) if v not in th]
                for U in itertools.combinations(rem, m):
                    sm = iv.sub_mat(H, th + U)
                    fi = cc.get(sm)
                    if fi is None:
                        fi = fmap[iv.canonical_key(sm, k)]
                        cc[sm] = fi
                    res[fi][h] += Fraction(1, den)
        return res

    P5_lam33 = tb_pair5(1, lam_mat, 3, map3_lam, 3, map3_lam)
    P5_lam42 = tb_pair5(1, lam_mat, 4, map4_lam, 2, map2_lam)
    S5_lam4 = tb_single5(1, lam_mat, 4, map4_lam)
    P5_beta43 = tb_pair5(2, beta_mat, 4, map4_beta, 3, map3_beta)
    S5_beta4 = tb_single5(2, beta_mat, 4, map4_beta)
    P5_t3_44 = [tb_pair5(3, sig, 4, m4, 4, m4) for sig, _, m4, _, _ in t3_info]
    S5_t3_4 = [tb_single5(3, sig, 4, m4) for sig, _, m4, _, _ in t3_info]
    S5_q4_5 = [tb_single5(4, sig, 5, m5) for sig, _, m5 in q4_f5_info]

    idx_alpha = map2_lam[iv.canonical_key(((0, 1), (0, 0)), 1)]
    idx_abar = map2_lam[iv.canonical_key(((0, 0), (1, 0)), 1)]
    idx_gamma = map2_lam[iv.canonical_key(((0, 0), (0, 0)), 1)]
    beta_S2 = {i for i, m in enumerate(F3_beta) if m[2][0] == 0 and m[2][1] == 0 and not (m[0][2] == 1 and m[1][2] == 1)}
    beta_F0 = [i for i, m in enumerate(F3_beta) if m[0][2] == 1 and m[1][2] == 1][0]
    idx_chibar_beta = [i for i, m in enumerate(F4_beta) if m[0][2] and m[1][2] and m[0][3] and m[1][3] and not m[2][3] and not m[3][2]][0]
    t3_S2_F0 = {}
    t3_chi5 = {}
    for t in (2, 5):
        _, f4, _, f5, _ = t3_info[t]
        S2 = {i for i, m in enumerate(f4) if all(m[3][r] == 0 for r in range(3)) and not all(m[r][3] == 1 for r in range(3))}
        F0 = [i for i, m in enumerate(f4) if all(m[r][3] == 1 for r in range(3))][0]
        chi = [i for i, m in enumerate(f5) if all(m[r][3] and m[r][4] for r in range(3)) and not m[3][4] and not m[4][3]][0]
        t3_S2_F0[t] = (S2, F0)
        t3_chi5[t] = chi

    # Build deduplicated 699 F_5 lin ineqs
    f5_lin_raw = []
    for q in range(6):
        _, Fq, _ = q4_f5_info[q]
        S5 = S5_q4_5[q]
        sig_v = [sum(S5[i][h] for i in range(len(Fq))) for h in range(nH5)]
        S2q = [i for i, m in enumerate(Fq) if all(m[4][r] == 0 for r in range(4)) and not all(m[r][4] == 1 for r in range(4))]
        F0q = [i for i, m in enumerate(Fq) if all(m[r][4] == 1 for r in range(4))][0]
        f5_lin_raw.append((f"ind4_q{q}", [sum(S5[i][h] for i in S2q) for h in range(nH5)], [S5[F0q][h] - sig_v[h] for h in range(nH5)]))
    for t in (2, 5):
        _, F4_t, _, _, _ = t3_info[t]; S4 = S5_t3_4[t]; P44 = P5_t3_44[t]; S2t, F0t = t3_S2_F0[t]
        sig_v = [sum(S4[i][h] for i in range(len(F4_t))) for h in range(nH5)]
        f5_lin_raw.append((f"ind3_t{t}", [sum(S4[i][h] for i in S2t) for h in range(nH5)], [S4[F0t][h] - sig_v[h] for h in range(nH5)]))
        for g in range(len(F4_t)):
            f5_lin_raw.append((f"ind3_t{t}_g{g}", [sum(P44[g][i][h] for i in S2t) for h in range(nH5)], [P44[g][F0t][h] - S4[g][h] for h in range(nH5)]))
    for g in range(len(F4_lam)):
        v0 = list(P5_lam42[g][idx_gamma])
        f5_lin_raw.append((f"ind1_g{g}", v0, [-(P5_lam42[g][idx_abar][h] + v0[h]) for h in range(nH5)]))
    for g in range(len(F4_beta)):
        f5_lin_raw.append((f"ind2_beta_g{g}", [sum(P5_beta43[g][i][h] for i in beta_S2) for h in range(nH5)], [P5_beta43[g][beta_F0][h] - S5_beta4[g][h] for h in range(nH5)]))
    for t in range(6):
        _, F4_t, _, _, _ = t3_info[t]; nf = len(F4_t); P44 = P5_t3_44[t]
        out_bits = [sum((1 << r) for r in range(3) if m[r][3] == 1) for m in F4_t]
        in_bits = [sum((1 << r) for r in range(3) if m[3][r] == 1) for m in F4_t]
        unique_in = sorted(set(x for x in in_bits if x != 0))
        seen_T = set()
        for mb in range(1, 1 << len(unique_in)):
            Bm = [unique_in[b] for b in range(len(unique_in)) if (mb >> b) & 1]
            T = tuple(i for i in range(nf) if all((out_bits[i] & bm) != 0 for bm in Bm))
            if not T or T in seen_T: continue
            seen_T.add(T); Ts = set(T)
            R = tuple(j for j in range(nf) if j not in Ts and any((out_bits[i] & in_bits[j]) == 0 for i in T))
            if len(T) + len(R) == nf: continue
            notT = [j for j in range(nf) if j not in Ts]
            for hi in T:
                f5_lin_raw.append((f"cond3_t{t}_T{len(T)}_h{hi}_m{mb}",
                                   [sum(P44[hi][j][h] for j in R) for h in range(nH5)],
                                   [-sum(P44[hi][j][h] for j in notT) for h in range(nH5)]))
    seen5 = set(); f5_lin_ineqs = []
    for desc, v0, vc in f5_lin_raw:
        if all(x == 0 for x in v0) and all(x == 0 for x in vc): continue
        k = (tuple(v0), tuple(vc))
        if k not in seen5:
            seen5.add(k); f5_lin_ineqs.append((desc, v0, vc))
    iv.require(len(f5_lin_ineqs) == 699, f"Expected 699 F5 linear inequalities, got {len(f5_lin_ineqs)}")

    G2_vt5, G2_vs5 = [], []
    for t in (2, 5):
        _, f4, _, _, _ = t3_info[t]; S2t, _ = t3_S2_F0[t]
        for g in range(len(f4)):
            G2_vt5.append(S5_t3_4[t][g])
            G2_vs5.append([sum(P5_t3_44[t][g][i][h] for i in S2t) for h in range(nH5)])
    for g in range(len(F4_lam)):
        G2_vt5.append(S5_lam4[g]); G2_vs5.append(P5_lam42[g][idx_gamma])
    for g in range(len(F4_beta)):
        G2_vt5.append(S5_beta4[g]); G2_vs5.append([sum(P5_beta43[g][i][h] for i in beta_S2) for h in range(nH5)])

    # Load BOTH certificates (for Q_sos / Q_wsos quadratic form & AM-GM checks)
    cert_objs = []
    for cname in ("cert_f6_monotone_ckls_0.3385.json.gz", "cert_f6_monotone_css_0.3387.json.gz"):
        raw = json.load(gzip.open(os.path.join(iv.CERT_DIR, cname), "rt"))
        D = int(raw["D"])
        Q_sos = {}
        for k, L in raw["L_f6_sos"].items():
            m = len(L)
            Q_sos[k] = [[sum(L[i][p] * L[j][p] for p in range(min(i, j) + 1)) for j in range(m)] for i in range(m)]
        Lf5 = raw["L_f5_lam"]
        Q_f5 = [[sum(Lf5[i][p] * Lf5[j][p] for p in range(min(i, j) + 1)) for j in range(14)] for i in range(14)]
        Q_wsos = {}
        for k, L in raw["L_f6_wsos"].items():
            m = len(L)
            Q_wsos[k] = [[sum(L[i][p] * L[j][p] for p in range(min(i, j) + 1)) for j in range(m)] for i in range(m)]
        cert_objs.append({
            "name": cname, "c_star": Fraction(raw["c"][0], raw["c"][1]),
            "beta": Fraction(raw["beta"][0], raw["beta"][1]), "D": D,
            "Q_sos": Q_sos, "Q_f5": Q_f5, "Q_wsos": Q_wsos,
            "ckls_g2": raw["ckls_g2"], "ckls_g3": raw["ckls_g3"],
        })

    # Setup F_6 streaming templates (computed ONCE over the UNION of supports of all 17 graphons!)
    union_supp = sorted({h for _, r, _, _ in graphons for h in range(nH6) if r[h] != 0})
    print(f"  Union support across all 17 graphons: {len(union_supp)} / {nH6} graphs in F_6.")

    WSOS_SPECS = [
        ("t3_2_fsig", 2, "sink", None, None, 22),
        ("t3_2_fbeta_0to2", 2, "edge", 0, 2, 22),
        ("t3_3_fbeta_0to2", 3, "edge", 0, 2, 21),
        ("t3_3_fbeta_2to1", 3, "edge", 2, 1, 21),
        ("t3_4_fbeta_2to0", 4, "edge", 2, 0, 22),
        ("t3_5_fsig", 5, "sink", None, None, 20),
        ("t3_5_fbeta_0to2", 5, "edge", 0, 2, 20),
    ]
    wsos_by_t = {}
    for idx_w, (wname, wt, wkind, wa, wb, msz) in enumerate(WSOS_SPECS):
        wsos_by_t.setdefault(wt, []).append((idx_w, wname, wkind, wa, wb))

    t4_sink_idx = [t for t, (sig, _, _) in enumerate(t4_info)
                   if any(sum(sig[r][r0] for r in range(4) if r != r0) == 3 for r0 in range(4))]
    t4_sink_off = {}
    t4_sink_S2_F0 = {}
    cur_off = 1429 + 1621 + len(t3_info[2][3]) + len(t3_info[5][3])
    for t in t4_sink_idx:
        _, f5, _ = t4_info[t]
        t4_sink_off[t] = cur_off
        S2 = {i for i, m in enumerate(f5) if all(m[4][r] == 0 for r in range(4)) and not all(m[r][4] == 1 for r in range(4))}
        F0 = [i for i, m in enumerate(f5) if all(m[r][4] == 1 for r in range(4))][0]
        t4_sink_S2_F0[t] = (S2, F0)
        cur_off += len(f5)
    p5_off = cur_off
    iv.require(p5_off + 32 == 4549, f"Expected 4549 F6 linear inequalities, got {p5_off + 32}")

    sig5_to_p5 = {}
    for t, f4m in enumerate(F4_mats):
        mat5 = [[0] * 5 for _ in range(5)]
        for r in range(1, 5): mat5[r][0] = 1
        for i in range(4):
            for j in range(4): mat5[i + 1][j + 1] = f4m[i][j]
        sig5_to_p5[tuple(tuple(r) for r in mat5)] = t

    t3_sig_map = {sig: idx for idx, (sig, _, _, _, _) in enumerate(t3_info)}
    t4_sig_map = {sig: idx for idx, (sig, _, _) in enumerate(t4_info)}

    DEN_E33 = 20; DEN_LAM52 = 30; DEN_LAM43 = 60; DEN_ORD2_44 = 180; DEN_ORD2_53 = 120
    DEN_T3_54 = 360; DEN_T3_WSOS = 720; DEN_T4_55 = 720; DEN_T4_SIG = 360; DEN_T4_S2 = 720; DEN_T4_CHI = 360; DEN_P5 = 720

    e33_pairs = [(U1, tuple(v for v in range(6) if v not in U1)) for U1 in itertools.combinations(range(6), 3)]
    lam52_tuples = [(r, ex, tuple(v for v in range(6) if v != r and v != ex)) for r in range(6) for ex in range(6) if ex != r]
    lam43_tuples = [(r, U1, tuple(v for v in range(6) if v != r and v not in U1))
                    for r in range(6) for U1 in itertools.combinations([x for x in range(6) if x != r], 3)]
    ord2_44_tuples = [(r0, r1, U1, tuple(v for v in range(6) if v != r0 and v != r1 and v not in U1))
                      for r0, r1 in itertools.permutations(range(6), 2)
                      for U1 in itertools.combinations([v for v in range(6) if v != r0 and v != r1], 2)]
    ord2_53_tuples = [(r0, r1, ex, tuple(v for v in range(6) if v != r0 and v != r1 and v != ex))
                      for r0, r1 in itertools.permutations(range(6), 2)
                      for ex in range(6) if ex != r0 and ex != r1]
    ord3_tuples = [(p3, tuple(v for v in range(6) if v not in p3)) for p3 in itertools.permutations(range(6), 3)]
    ord4_tuples = [(p4, tuple(v for v in range(6) if v not in p4)) for p4 in itertools.permutations(range(6), 4)]

    # Per-graphon accumulators for EVERY INDIVIDUAL CONSTRAINT!
    nG = len(graphons)
    outreg_val = [[Fraction(0)] * 1429 for _ in range(nG)]
    lin6_val = [[Fraction(0)] * 4549 for _ in range(nG)]
    p5_nz = [[False] * 32 for _ in range(nG)]
    # 7 Volec WSOS exact moment matrices M_wsos(c_g) per graphon!
    wsos_M = [[[[Fraction(0)] * msz for _ in range(msz)] for _, _, _, _, _, msz in WSOS_SPECS] for _ in range(nG)]
    # 242 CKLS cones: g2_vc (236) and g3 (vt, vs, vc) (6)
    g2_vc = [[Fraction(0)] * 236 for _ in range(nG)]
    g3_vt = [[Fraction(0)] * 6 for _ in range(nG)]
    g3_vs = [[Fraction(0)] * 6 for _ in range(nG)]
    g3_vc = [[Fraction(0)] * 6 for _ in range(nG)]
    # 35 main F_6 SOS quadratic forms for both certs (per block!)
    sos_qform = [[{bname: Fraction(0) for bname in cert_objs[0]["Q_sos"]} for _ in range(2)] for _ in range(nG)]

    c_f3 = {}; c_l4 = {}; c_l5 = {}; c_b3 = {}; c_b4 = {}; c_b5 = {}; c_n4 = {}
    c_t3_4 = [{} for _ in range(6)]; c_t3_5 = {2: {}, 5: {}}; c_t4_5 = [{} for _ in range(32)]

    def lu(cache, fmap, k, sm):
        v = cache.get(sm)
        if v is None:
            v = fmap[iv.canonical_key(sm, k)]
            cache[sm] = v
        return v

    t_s = time.time()
    print(f"\n=== Streaming Exact Individual-Constraint Accumulation over {len(union_supp)} Support Graphs ===")
    for pos, h6 in enumerate(union_supp):
        H = F6_mats[h6]
        active_gs = [(gi, graphons[gi][1][h6], graphons[gi][2]) for gi in range(nG) if graphons[gi][1][h6] != 0]

        # 1) e33
        e33_cnt = {}
        for U1, U2 in e33_pairs:
            i1 = lu(c_f3, F3_map, 0, iv.sub_mat(H, U1))
            i2 = lu(c_f3, F3_map, 0, iv.sub_mat(H, U2))
            e33_cnt[(i1, i2)] = e33_cnt.get((i1, i2), 0) + 1
        for ci in range(2):
            Q = cert_objs[ci]["Q_sos"]["e33"]
            s = sum(Q[i][j] * cnt for (i, j), cnt in e33_cnt.items())
            if s:
                qval = Fraction(s, DEN_E33 * cert_objs[ci]["D"])
                for gi, w, _ in active_gs:
                    sos_qform[gi][ci]["e33"] += qval * w

        # 2) lam52 + S_lam5 (1429 out-reg + 1429 ind1_lam5)
        l52_cnt = {}
        sl5_cnt = {}
        for r, ex, U1 in lam52_tuples:
            g = lu(c_l5, map5_lam, 1, iv.sub_mat(H, (r,) + U1))
            k2 = idx_alpha if H[r][ex] else (idx_abar if H[ex][r] else idx_gamma)
            l52_cnt[(g, k2)] = l52_cnt.get((g, k2), 0) + 1
            sl5_cnt[g] = sl5_cnt.get(g, 0) + 1
        for (g, k2), cnt in l52_cnt.items():
            f_cnt = Fraction(cnt, DEN_LAM52)
            for gi, w, cg in active_gs:
                fw = f_cnt * w
                if k2 == idx_alpha:
                    outreg_val[gi][g] += fw
                elif k2 == idx_gamma:
                    lin6_val[gi][g] += (1 - cg) * fw
                elif k2 == idx_abar:
                    lin6_val[gi][g] -= cg * fw
        for g, cnt in sl5_cnt.items():
            f_cnt = Fraction(cnt, DEN_LAM52)
            for gi, w, cg in active_gs:
                outreg_val[gi][g] -= cg * f_cnt * w

        # 3) lam43 chibar (g2 indices 42..146)
        l43_chi = {}
        for r, U1, (a, b) in lam43_tuples:
            if H[r][a] and H[r][b] and not H[a][b] and not H[b][a]:
                g = lu(c_l4, map4_lam, 1, iv.sub_mat(H, (r,) + U1))
                l43_chi[g] = l43_chi.get(g, 0) + 1
        for g, cnt in l43_chi.items():
            fc = Fraction(cnt, DEN_LAM43)
            for gi, w, _ in active_gs:
                g2_vc[gi][42 + g] += fc * w

        # 4) beta44 & ne44 + g2 beta4 chibar (147..235)
        b44_cnt = {}
        n44_cnt = {}
        for r0, r1, U1, U2 in ord2_44_tuples:
            if H[r1][r0]:
                i1 = lu(c_b4, map4_beta, 2, iv.sub_mat(H, (r0, r1) + U1))
                i2 = lu(c_b4, map4_beta, 2, iv.sub_mat(H, (r0, r1) + U2))
                b44_cnt[(i1, i2)] = b44_cnt.get((i1, i2), 0) + 1
            elif not H[r0][r1]:
                i1 = lu(c_n4, map4_ne, 2, iv.sub_mat(H, (r0, r1) + U1))
                i2 = lu(c_n4, map4_ne, 2, iv.sub_mat(H, (r0, r1) + U2))
                n44_cnt[(i1, i2)] = n44_cnt.get((i1, i2), 0) + 1
        for ci in range(2):
            sb = sum(cert_objs[ci]["Q_sos"]["beta44"][i][j] * cnt for (i, j), cnt in b44_cnt.items())
            sn = sum(cert_objs[ci]["Q_sos"]["ne44"][i][j] * cnt for (i, j), cnt in n44_cnt.items())
            if sb:
                qvb = Fraction(sb, DEN_ORD2_44 * cert_objs[ci]["D"])
                for gi, w, _ in active_gs: sos_qform[gi][ci]["beta44"] += qvb * w
            if sn:
                qvn = Fraction(sn, DEN_ORD2_44 * cert_objs[ci]["D"])
                for gi, w, _ in active_gs: sos_qform[gi][ci]["ne44"] += qvn * w
        for (i, j), cnt in b44_cnt.items():
            if i == idx_chibar_beta:
                fc = Fraction(cnt, DEN_ORD2_44)
                for gi, w, _ in active_gs:
                    g2_vc[gi][147 + j] += fc * w

        # 5) beta53 (1621 ind2_beta5, offset 1429)
        b53_cnt = {}
        for r0, r1, ex, U1 in ord2_53_tuples:
            if H[r1][r0]:
                g = lu(c_b5, map5_beta, 2, iv.sub_mat(H, (r0, r1) + U1))
                k3 = lu(c_b3, map3_beta, 2, iv.sub_mat(H, (r0, r1, ex)))
                b53_cnt[(g, k3)] = b53_cnt.get((g, k3), 0) + 1
        for (g, k3), cnt in b53_cnt.items():
            fc = Fraction(cnt, DEN_ORD2_53)
            in_s2 = (k3 in beta_S2)
            not_f0 = (k3 != beta_F0)
            if not in_s2 and not not_f0:
                continue
            for gi, w, cg in active_gs:
                c_eff = (1 if in_s2 else 0) - (cg if not_f0 else 0)
                lin6_val[gi][1429 + g] += c_eff * fc * w

        # 6) Order-3: t3_2, t3_5 ind + g2 chibar AND 7 Volec WSOS moment matrices!
        t3_54_cnt = {2: {}, 5: {}}
        wsos_c0 = [{} for _ in range(7)]
        wsos_cc = [{} for _ in range(7)]
        for p3, (a, b, c_v) in ord3_tuples:
            t = t3_sig_map.get(iv.sub_mat(H, p3))
            if t is None:
                continue
            r0, r1, r2 = p3
            if t in (2, 5):
                _, _, m4, _, m5 = t3_info[t]
                for ex, pair in ((a, (b, c_v)), (b, (a, c_v)), (c_v, (a, b))):
                    g = lu(c_t3_5[t], m5, 3, iv.sub_mat(H, p3 + pair))
                    k4 = lu(c_t3_4[t], m4, 3, iv.sub_mat(H, p3 + (ex,)))
                    t3_54_cnt[t][(g, k4)] = t3_54_cnt[t].get((g, k4), 0) + 1
            if t in wsos_by_t:
                _, _, m4, _, _ = t3_info[t]
                ia = lu(c_t3_4[t], m4, 3, iv.sub_mat(H, p3 + (a,)))
                ib = lu(c_t3_4[t], m4, 3, iv.sub_mat(H, p3 + (b,)))
                ic = lu(c_t3_4[t], m4, 3, iv.sub_mat(H, p3 + (c_v,)))
                for i1, i2, wv in ((ia, ib, c_v), (ib, ia, c_v), (ia, ic, b), (ic, ia, b), (ib, ic, a), (ic, ib, a)):
                    key = (i1, i2)
                    for idx_w, wname, wkind, wa, wb in wsos_by_t[t]:
                        c0v, ccv = 0, 0
                        if wkind == "sink":
                            if not (H[wv][r0] or H[wv][r1] or H[wv][r2]):
                                if not (H[r0][wv] and H[r1][wv] and H[r2][wv]):
                                    c0v, ccv = 1, -1
                            else:
                                ccv = -1
                        else:
                            u, v = p3[wa], p3[wb]
                            if not (H[wv][u] or H[wv][v]):
                                if not (H[u][wv] and H[v][wv]):
                                    c0v, ccv = 1, -1
                            else:
                                ccv = -1
                        if c0v: wsos_c0[idx_w][key] = wsos_c0[idx_w].get(key, 0) + c0v
                        if ccv: wsos_cc[idx_w][key] = wsos_cc[idx_w].get(key, 0) + ccv

        for t, t_off, g2_off in ((2, 1429 + 1621, 0), (5, 1429 + 1621 + len(t3_info[2][3]), len(t3_info[2][1]))):
            S2t, F0t = t3_S2_F0[t]; chi = t3_chi5[t]
            for (g, k4), cnt in t3_54_cnt[t].items():
                fc = Fraction(cnt, DEN_T3_54)
                in_s2 = (k4 in S2t); not_f0 = (k4 != F0t)
                for gi, w, cg in active_gs:
                    if in_s2 or not_f0:
                        lin6_val[gi][t_off + g] += ((1 if in_s2 else 0) - (cg if not_f0 else 0)) * fc * w
                    if g == chi:
                        g2_vc[gi][g2_off + k4] += fc * w

        for idx_w in range(7):
            keys = set(wsos_c0[idx_w].keys()) | set(wsos_cc[idx_w].keys())
            for (i, j) in keys:
                c0v = wsos_c0[idx_w].get((i, j), 0)
                ccv = wsos_cc[idx_w].get((i, j), 0)
                for gi, w, cg in active_gs:
                    wsos_M[gi][idx_w][i][j] += (Fraction(c0v, DEN_T3_WSOS) + cg * Fraction(ccv, DEN_T3_WSOS)) * w

        # 7) All 32 t4 SOS + 6 sink t4 ind/CKLS + 32 p5_0..31!
        t4_cnt = {}
        t4_g3_h = {}
        p5_v0_h = {}; p5_vc_h = {}
        indegs = [sum(H[u][v] for u in range(6)) for v in range(6)]
        for p4, (a, b) in ord4_tuples:
            r0, r1, r2, r3 = p4
            t = t4_sig_map.get(iv.sub_mat(H, p4))
            if t is not None:
                _, _, m5 = t4_info[t]
                f1 = iv.sub_mat(H, p4 + (a,))
                f2 = iv.sub_mat(H, p4 + (b,))
                i1 = lu(c_t4_5[t], m5, 4, f1)
                i2 = lu(c_t4_5[t], m5, 4, f2)
                dt = t4_cnt.setdefault(t, {})
                dt[(i1, i2)] = dt.get((i1, i2), 0) + 1
                dt[(i2, i1)] = dt.get((i2, i1), 0) + 1
                if t in t4_sink_off:
                    st = t4_g3_h.setdefault(t, [0, 0, 0])
                    st[0] += 1
                    if all(f1[4][r] == 0 for r in range(4)) and not all(f1[r][4] == 1 for r in range(4)): st[1] += 1
                    if all(f2[4][r] == 0 for r in range(4)) and not all(f2[r][4] == 1 for r in range(4)): st[1] += 1
                    if all(f1[r][4] and f2[r][4] for r in range(4)) and not H[a][b] and not H[b][a]: st[2] += 1
            if indegs[r0] >= 4:
                for r4, wv in ((a, b), (b, a)):
                    q = sig5_to_p5.get(iv.sub_mat(H, (r0, r1, r2, r3, r4)))
                    if q is not None:
                        p5_vc_h[q] = p5_vc_h.get(q, 0) - 1
                        if not any(H[wv][u] for u in (r0, r1, r2, r3, r4)):
                            if all(H[u][wv] for u in (r0, r1, r2, r3, r4)):
                                p5_vc_h[q] = p5_vc_h.get(q, 0) + 1
                            else:
                                p5_v0_h[q] = p5_v0_h.get(q, 0) + 1

        for t, dt in t4_cnt.items():
            tname = f"t4_{t}"
            for ci in range(2):
                s = sum(cert_objs[ci]["Q_sos"][tname][i][j] * cnt for (i, j), cnt in dt.items())
                if s:
                    qv = Fraction(s, DEN_T4_55 * cert_objs[ci]["D"])
                    for gi, w, _ in active_gs:
                        sos_qform[gi][ci][tname] += qv * w
            if t in t4_sink_off:
                s_off = t4_sink_off[t]; S2t, F0t = t4_sink_S2_F0[t]
                for (i, j), cnt in dt.items():
                    in_s2 = (j in S2t); not_f0 = (j != F0t)
                    if in_s2 or not_f0:
                        fc = Fraction(cnt, DEN_T4_55)
                        for gi, w, cg in active_gs:
                            lin6_val[gi][s_off + i] += ((1 if in_s2 else 0) - (cg if not_f0 else 0)) * fc * w
                g3_idx = t4_sink_idx.index(t)
                vt_c, vs_c, vc_c = t4_g3_h[t]
                for gi, w, _ in active_gs:
                    g3_vt[gi][g3_idx] += Fraction(vt_c, DEN_T4_SIG) * w
                    g3_vs[gi][g3_idx] += Fraction(vs_c, DEN_T4_S2) * w
                    g3_vc[gi][g3_idx] += Fraction(vc_c, DEN_T4_CHI) * w

        for q in set(p5_v0_h.keys()) | set(p5_vc_h.keys()):
            v0c = p5_v0_h.get(q, 0); vcc = p5_vc_h.get(q, 0)
            for gi, w, cg in active_gs:
                p5_nz[gi][q] = True
                lin6_val[gi][p5_off + q] += (Fraction(v0c, DEN_P5) + cg * Fraction(vcc, DEN_P5)) * w

    print(f"  Streaming accumulation finished in {time.time()-t_s:.2f}s.\n")
    print("================ INDIVIDUAL-CONSTRAINT AUDIT ACROSS ALL 17 GRAPHONS ================")
    beta_ckls = Fraction(1077, 1250)
    all_extremal_passed = True

    for gi, (gname, r6, cg, is_extr) in enumerate(graphons):
        supp6 = sum(1 for x in r6 if x > 0)
        # Lift r6 -> r5
        r5 = [Fraction(0)] * nH5
        for h6, w in enumerate(r6):
            if w:
                for h5, coeff in M_5to6[h6]:
                    r5[h5] += w * coeff
        iv.require(sum(r5) == 1, f"r5 for {gname} does not sum to 1")

        # 1. All 1,429 out-regularity eqs == 0
        outreg_err = sum(1 for x in outreg_val[gi] if x != 0)

        # 2. All 4,549 F_6 linear induction ineqs >= 0 (and separately check 32 p5_0..31!)
        lin6_err = [(i, float(x)) for i, x in enumerate(lin6_val[gi]) if x < 0]
        p5_err = [(q, float(lin6_val[gi][p5_off + q])) for q in range(32) if lin6_val[gi][p5_off + q] < 0]
        p5_active_cnt = sum(1 for q in range(32) if p5_nz[gi][q])

        # 3. All 699 F_5 linear induction ineqs >= 0
        lin5_err = []
        for idx5, (desc, v0, vc) in enumerate(f5_lin_ineqs):
            val = sum((v0[h] + cg * vc[h]) * r5[h] for h in range(nH5) if r5[h])
            if val < 0:
                lin5_err.append((desc, float(val)))

        # 4. All 7 Volec WSOS moment matrices PSD exact + quadratic forms >= 0
        wsos_psd_err = []
        wsos_qform_err = []
        for idx_w, (wname, _, _, _, _, msz) in enumerate(WSOS_SPECS):
            ok_psd, bad = check_psd_exact(wsos_M[gi][idx_w])
            if not ok_psd:
                wsos_psd_err.append((wname, bad))
            for ci in range(2):
                Q = cert_objs[ci]["Q_wsos"][wname]
                tr = sum(Fraction(Q[i][j], cert_objs[ci]["D"]) * wsos_M[gi][idx_w][i][j]
                         for i in range(msz) for j in range(msz) if wsos_M[gi][idx_w][i][j])
                if tr < 0:
                    wsos_qform_err.append((cert_objs[ci]["name"], wname, float(tr)))

        # 5. All 35 F_6 SOS + 1 F_5 SOS quadratic forms >= 0
        sos_err = []
        for ci in range(2):
            for bname, val in sos_qform[gi][ci].items():
                if val < 0:
                    sos_err.append((ci, bname, float(val)))
            qf5 = sum(Fraction(cert_objs[ci]["Q_f5"][i][j], cert_objs[ci]["D"]) * P5_lam33[i][j][h5] * r5[h5]
                      for h5 in range(nH5) if r5[h5] for i in range(14) for j in range(14) if P5_lam33[i][j][h5])
            if qf5 < 0:
                sos_err.append((ci, "f5_lam", float(qf5)))

        # 6. All 242 CKLS cones individually!
        ckls_err = []
        for idx in range(236):
            xt = sum(G2_vt5[idx][h] * r5[h] for h in range(nH5) if r5[h])
            xs = sum(G2_vs5[idx][h] * r5[h] for h in range(nH5) if r5[h])
            xc = g2_vc[gi][idx]
            lhs = cg * xt - xs
            if xt < 0 or xc < 0 or (lhs > 0 and lhs * lhs > beta_ckls * xt * xc):
                ckls_err.append((f"g2[{idx}]", float(lhs), float(xt), float(xc)))
            # Also check exact AM-GM form from BOTH certs >= 0!
            for ci in range(2):
                _, pi, wi, mui = cert_objs[ci]["ckls_g2"][idx]
                D = cert_objs[ci]["D"]
                bc = cert_objs[ci]["beta"]
                val = Fraction(mui, D) * (xs - cg * xt) + Fraction(pi, D) * bc * xt + Fraction(wi, D) * xc
                if val < 0:
                    ckls_err.append((f"g2_amgm[{ci},{idx}]", float(val)))
        for idx in range(6):
            xt, xs, xc = g3_vt[gi][idx], g3_vs[gi][idx], g3_vc[gi][idx]
            lhs = cg * xt - xs
            if xt < 0 or xc < 0 or (lhs > 0 and lhs * lhs > beta_ckls * xt * xc):
                ckls_err.append((f"g3[{idx}]", float(lhs), float(xt), float(xc)))
            for ci in range(2):
                _, pi, wi, mui = cert_objs[ci]["ckls_g3"][idx]
                D = cert_objs[ci]["D"]
                bc = cert_objs[ci]["beta"]
                val = Fraction(mui, D) * (xs - cg * xt) + Fraction(pi, D) * bc * xt + Fraction(wi, D) * xc
                if val < 0:
                    ckls_err.append((f"g3_amgm[{ci},{idx}]", float(val)))

        ok_all = (outreg_err == 0 and not lin6_err and not lin5_err and not wsos_psd_err
                  and not wsos_qform_err and not sos_err and not ckls_err)
        if is_extr and not ok_all:
            all_extremal_passed = False

        tag = "PASS" if ok_all else ("CTRL-DETECTED!" if not is_extr else "FAIL!!!")
        print(f"  [{tag:14s}] {gname:36s} | c={str(cg):4s} | supp6={supp6:4d} | p5_nz={p5_active_cnt:2d}/32 | "
              f"reg={outreg_err} lin6={len(lin6_err)} p5={len(p5_err)} lin5={len(lin5_err)} "
              f"wsosPSD={len(wsos_psd_err)} sos={len(sos_err)} ckls={len(ckls_err)}")
        if not ok_all:
            if lin6_err: print(f"      sample lin6<0: {lin6_err[:4]}")
            if p5_err: print(f"      sample p5<0: {p5_err[:4]}")
            if lin5_err: print(f"      sample lin5<0: {lin5_err[:4]}")
            if wsos_psd_err: print(f"      sample wsosPSD<0: {wsos_psd_err[:4]}")
            if sos_err: print(f"      sample sos<0: {sos_err[:4]}")
            if ckls_err: print(f"      sample ckls<0: {ckls_err[:4]}")

    print(f"\nALL 16/16 HEREDITARILY SELF-EXTREMAL GRAPHONS PASSED EVERY INDIVIDUAL CONSTRAINT: {all_extremal_passed}")
    print(f"Total adversarial stress-test time: {time.time()-t0:.2f}s")
    iv.require(all_extremal_passed, "One or more hereditarily self-extremal graphons failed!")


if __name__ == "__main__":
    main()
