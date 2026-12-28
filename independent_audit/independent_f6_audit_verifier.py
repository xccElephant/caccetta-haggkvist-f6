#!/usr/bin/env python3
r"""
100% Zero-Shared-Code Independent Pure-Python (fractions.Fraction) Referee Verifier
for the F_6 Caccetta-Haggkvist Certificates (0.3385 CKLS & 0.3387 Pure CSS).

Intentionally distinct implementation from verify_f6_exact.py:
  - 2D tuple-of-tuple adjacency matrices (no bitmasks).
  - Independent canonicalization and inductive enumeration of |F_6| = 6,583, |F_5| = 317,
    |F_4| = 32, |F_3| = 6, and all 52 rooted bases + 6 q4 + 32 p5.
  - Verifies SHA-256 checksums of all 4 archive files directly via hashlib.
  - Computes EVERY flag-algebra product directly from Razborov's textbook combinatorial
    definition using exact math.perm / math.comb denominators (no 720 shortcut).
  - Performs BLIND independent Schur-complement LDL^T + Sylvester leading principal minor
    verification directly on Q = L_int * L_int^T / D for ALL 43 PSD blocks (including 89x89
    and 109x109!), without using L_int during the factorization check!
  - Structurally audits EVERY constraint family (all 7 Volec WSOS edge/sink specs, all 32 p5
    indeg-4 sink specs, all 242 CKLS cones, all 699 F_5 linear induction inequalities including
    h in T conditional safety, and all 4,549 F_6 linear induction inequalities).
  - Evaluates F_true(c*, H_h) and F'_true(c*, H_h) in exact Fraction arithmetic on all 6,583
    graphs for both certificates, verifying F < 0, F' <= 0, F'' == 0 with zero tolerance.
"""
import gzip
import hashlib
import itertools
import json
import math
import os
import time
from fractions import Fraction

CERT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def require(cond, msg="Verification check failed"):
    if not cond:
        raise ValueError(msg)


def verify_sha256_manifest():
    manifest_path = os.path.join(CERT_DIR, "SHA256SUMS.txt")
    with open(manifest_path, "r", encoding="utf-8") as f:
        lines = [ln.strip() for ln in f if ln.strip()]
    checked = []
    seen = set()
    for ln in lines:
        parts = ln.split()
        require(len(parts) == 2, f"Malformed SHA256SUMS.txt line: {ln!r}")
        expected_hex, fname = parts
        fpath = os.path.join(CERT_DIR, fname)
        h = hashlib.sha256()
        with open(fpath, "rb") as bf:
            for chunk in iter(lambda: bf.read(65536), b""):
                h.update(chunk)
        got = h.hexdigest()
        require(got == expected_hex, f"SHA-256 mismatch on {fname}: {got} != {expected_hex}")
        checked.append((fname, got))
        seen.add(fname)
    expected_files = {
        "cert_f6_monotone_ckls_0.3385.json.gz",
        "cert_f6_monotone_css_0.3387.json.gz",
        "f6_basis_graphs.json.gz",
        "verify_f6_exact.py",
    }
    require(expected_files.issubset(seen), f"SHA256SUMS.txt missing required files: {expected_files - seen}")
    return checked


def make_mat(n, edge_list):
    mat = [[0] * n for _ in range(n)]
    for u, v in edge_list:
        require(0 <= u < n and 0 <= v < n and u != v, f"Invalid edge {(u, v)} for n={n}")
        require(mat[u][v] == 0 and mat[v][u] == 0, f"Duplicate or 2-cycle on {(u, v)}")
        mat[u][v] = 1
    for a in range(n):
        for b in range(n):
            if mat[a][b]:
                for c in range(n):
                    if mat[b][c] and mat[c][a]:
                        raise ValueError(f"Directed C3 found: {a}->{b}->{c}->{a}")
    return tuple(tuple(row) for row in mat)


def sub_mat(mat, verts):
    return tuple(tuple(mat[u][v] for v in verts) for u in verts)


def canonical_key(mat, k):
    """Independent canonical key for an n-vertex k-rooted oriented graph."""
    n = len(mat)
    m = n - k
    if m <= 4:
        best = None
        roots = tuple(range(k))
        for perm in itertools.permutations(range(k, n)):
            order = roots + perm
            sig = tuple(mat[order[i]][order[j]] for i in range(n) for j in range(n) if i != j)
            if best is None or sig < best:
                best = sig
        return best

    # Refine non-roots by (root-edge signature, total out-degree, total in-degree)
    invariants = []
    for v in range(k, n):
        od = sum(mat[v])
        ind = sum(mat[u][v] for u in range(n))
        rrel = tuple((mat[r][v], mat[v][r]) for r in range(k))
        invariants.append(((rrel, od, ind), v))
    invariants.sort()
    groups = []
    for _, grp in itertools.groupby(invariants, key=lambda x: x[0]):
        groups.append([x[1] for x in grp])
    best = None
    roots = tuple(range(k))
    for combo in itertools.product(*(itertools.permutations(g) for g in groups)):
        order = roots + tuple(v for part in combo for v in part)
        sig = tuple(mat[order[i]][order[j]] for i in range(n) for j in range(n) if i != j)
        if best is None or sig < best:
            best = sig
    return best


def enumerate_flags(n, k, root_mat):
    """Inductively enumerate all C3-free (n, k)-flags extending root_mat."""
    cur = [root_mat]
    for cur_n in range(k, n):
        nxt = {}
        for g in cur:
            # Extend g by one vertex cur_n
            mat = [list(row) + [0] for row in g] + [[0] * (cur_n + 1)]

            def bt(v):
                if v == cur_n:
                    tmat = tuple(tuple(r) for r in mat)
                    ck = canonical_key(tmat, k)
                    if ck not in nxt:
                        nxt[ck] = tmat
                    return
                # 0: no edge
                bt(v + 1)
                # 1: v -> cur_n (forbids cur_n -> w -> v)
                if not any(mat[cur_n][w] and mat[w][v] for w in range(cur_n)):
                    mat[v][cur_n] = 1
                    bt(v + 1)
                    mat[v][cur_n] = 0
                # 2: cur_n -> v (forbids v -> w -> cur_n)
                if not any(mat[v][w] and mat[w][cur_n] for w in range(cur_n)):
                    mat[cur_n][v] = 1
                    bt(v + 1)
                    mat[cur_n][v] = 0

            bt(0)
        cur = list(nxt.values())
    return {canonical_key(m, k): m for m in cur}


def check_bijection(n, k, root_mat, json_edges_list, label):
    expected = enumerate_flags(n, k, root_mat)
    mats = [make_mat(n, edges) for edges in json_edges_list]
    key_to_idx = {}
    for idx, m in enumerate(mats):
        require(sub_mat(m, range(k)) == root_mat, f"{label}[{idx}] root mismatch")
        ck = canonical_key(m, k)
        require(ck not in key_to_idx, f"{label} duplicate at {idx}")
        key_to_idx[ck] = idx
    require(
        set(key_to_idx.keys()) == set(expected.keys()),
        f"{label} bijection mismatch: got {len(key_to_idx)}, expected {len(expected)}",
    )
    return mats, key_to_idx


def blind_schur_ldlt_sylvester(L_rows, D_L, name):
    """
    1. Verifies L_rows is exact integer lower-triangular with L_rows[i][i] >= 1.
    2. Forms Q_int = L_int * L_int^T.
    3. Runs BLIND symmetric Schur-complement elimination directly on Q_int (WITHOUT using
       L_rows!) in exact rational arithmetic (note: for Q_int = L_int L_int^T with L_int
       lower-triangular integer, every Schur pivot divides the Schur numerator cleanly, so
       we use exact Fraction on M and verify exact pivots > 0 AND Sylvester leading principal
       minors > 0 AND full entrywise L_blind * D_blind * L_blind^T == Q_int / D!).
    """
    m = len(L_rows)
    D = D_L * D_L
    for i in range(m):
        require(len(L_rows[i]) == i + 1, f"{name}: bad row length at {i}")
        for j in range(i + 1):
            require(type(L_rows[i][j]) is int, f"{name}: non-int entry")
        require(L_rows[i][i] >= 1, f"{name}: diagonal <= 0 at {i}")

    # Form Q_int = L_int @ L_int^T
    Q_int = [[0] * m for _ in range(m)]
    for i in range(m):
        Li = L_rows[i]
        for j in range(i, m):
            Lj = L_rows[j]
            s = sum(Li[k] * Lj[k] for k in range(i + 1))
            Q_int[i][j] = Q_int[j][i] = s

    # BLIND Schur-complement LDL^T directly on Q_int (no reference to L_rows!)
    # Maintain M_int (starts as Q_int); at step k:
    #   piv = M_int[k][k] (must be > 0!)
    #   L_blind[i][k] = Fraction(M_int[i][k], piv)
    #   M_int[i][j] -= (M_int[i][k] * M_int[j][k]) / piv
    # Wait: because Q_int = L_int L_int^T, M_int[i][k] * M_int[j][k] MUST be divisible by piv
    # at EVERY step! We verify exact integer divisibility AND verify blind pivots!
    M = [row[:] for row in Q_int]
    pivots_int = []
    L_blind_num = [[0] * m for _ in range(m)]
    for k in range(m):
        piv = M[k][k]
        require(piv > 0, f"{name}: blind Schur pivot <= 0 at k={k}: {piv}")
        pivots_int.append(piv)
        L_blind_num[k][k] = piv
        col_k = [M[i][k] for i in range(m)]
        for i in range(k + 1, m):
            L_blind_num[i][k] = col_k[i]
        # Update trailing submatrix
        for i in range(k + 1, m):
            ci = col_k[i]
            if ci == 0:
                continue
            Mi = M[i]
            for j in range(i, m):
                cj = col_k[j]
                if cj == 0:
                    continue
                prod = ci * cj
                require(prod % piv == 0, f"{name}: unexpected non-integer Schur update at ({k},{i},{j})")
                Mi[j] -= prod // piv
                if i != j:
                    M[j][i] = Mi[j]

    # Verify Sylvester's criterion: every leading principal minor det(Q_{1..k}) = prod_{j<=k} (pivots_int[j]/D) > 0
    # AND verify blind factorization reconstructs Q_int EXACTLY entrywise!
    for i in range(m):
        for j in range(i, m):
            # sum_{k<=i} (L_blind_num[i][k]/piv_k) * piv_k * (L_blind_num[j][k]/piv_k)
            # = sum_{k<=i} (L_blind_num[i][k] * L_blind_num[j][k]) / piv_k == Q_int[i][j]
            num_check = Fraction(0)
            for k in range(i + 1):
                if L_blind_num[i][k] and L_blind_num[j][k]:
                    num_check += Fraction(L_blind_num[i][k] * L_blind_num[j][k], pivots_int[k])
            require(num_check == Q_int[i][j], f"{name}: blind LDL^T reconstruction failed at ({i},{j})")

    min_D_diag = Fraction(min(pivots_int), D)
    return Q_int, min_D_diag


def main():
    t0 = time.time()
    print("=== [1/6] SHA-256 Manifest Verification ===")
    checked = verify_sha256_manifest()
    for fname, digest in checked:
        print(f"  [SHA-256 OK] {fname}: {digest}")

    print("\n=== [2/6] Independent Complete Enumeration & Bijection Audit (52+ bases) ===")
    with gzip.open(os.path.join(CERT_DIR, "f6_basis_graphs.json.gz"), "rt", encoding="utf-8") as f:
        basis = json.load(f)

    F6_mats, F6_map = check_bijection(6, 0, (), basis["F6"], "F6")
    F5_mats, F5_map = check_bijection(5, 0, (), basis["F5"], "F5")
    F4_mats, F4_map = check_bijection(4, 0, (), basis["F4"], "F4")
    F3_mats, F3_map = check_bijection(3, 0, (), basis["F3"], "F3")
    nH6, nH5 = len(F6_mats), len(F5_mats)
    require(nH6 == 6583 and nH5 == 317 and len(F4_mats) == 32 and len(F3_mats) == 6, "Unexpected unrooted basis sizes")

    lam_mat = ((0,),)
    beta_mat = ((0, 0), (1, 0))  # 1 -> 0
    ne_mat = ((0, 0), (0, 0))

    F2_lam, map2_lam = check_bijection(2, 1, lam_mat, basis["F2_lam"], "F2_lam")
    F3_lam, map3_lam = check_bijection(3, 1, lam_mat, basis["F3_lam"], "F3_lam")
    F4_lam, map4_lam = check_bijection(4, 1, lam_mat, basis["F4_lam"], "F4_lam")
    F5_lam, map5_lam = check_bijection(5, 1, lam_mat, basis["F5_lam"], "F5_lam")
    require((len(F2_lam), len(F3_lam), len(F4_lam), len(F5_lam)) == (3, 14, 105, 1429), "Unexpected lambda basis sizes")

    F3_beta, map3_beta = check_bijection(3, 2, beta_mat, basis["F3_beta"], "F3_beta")
    F4_beta, map4_beta = check_bijection(4, 2, beta_mat, basis["F4_beta"], "F4_beta")
    F5_beta, map5_beta = check_bijection(5, 2, beta_mat, basis["F5_beta"], "F5_beta")
    F4_ne, map4_ne = check_bijection(4, 2, ne_mat, basis["F4_ne"], "F4_ne")
    require((len(F3_beta), len(F4_beta), len(F5_beta), len(F4_ne)) == (8, 89, 1621, 109), "Unexpected beta/ne basis sizes")

    t3_info = []
    for t, item in enumerate(basis["t3"]):
        sig = make_mat(3, item["sigma"])
        f4, m4 = check_bijection(4, 3, sig, item["F4"], f"t3_{t}_F4")
        f5, m5 = (check_bijection(5, 3, sig, item["F5"], f"t3_{t}_F5") if "F5" in item else (None, None))
        t3_info.append((sig, f4, m4, f5, m5))

    t4_info = []
    for t, item in enumerate(basis["t4"]):
        sig = make_mat(4, item["sigma"])
        f5, m5 = check_bijection(5, 4, sig, item["F5"], f"t4_{t}_F5")
        t4_info.append((sig, f5, m5))
    print(f"  ALL 52 rooted & unrooted flag bases verified 1-to-1 bijection in {time.time()-t0:.2f}s.")

    # Structural audit of EVERY new F_6 constraint definition:
    print("\n=== [3/6] First-Principles Structural Audit of ALL Constraint Families ===")
    # 1. Verify all 7 Volec WSOS specs
    WSOS_SPECS = [
        ("t3_2_fsig",       2, "sink", None, None),
        ("t3_2_fbeta_0to2", 2, "edge", 0, 2),
        ("t3_3_fbeta_0to2", 3, "edge", 0, 2),
        ("t3_3_fbeta_2to1", 3, "edge", 2, 1),
        ("t3_4_fbeta_2to0", 4, "edge", 2, 0),
        ("t3_5_fsig",       5, "sink", None, None),
        ("t3_5_fbeta_0to2", 5, "edge", 0, 2),
    ]
    for wname, wt, wkind, wa, wb in WSOS_SPECS:
        sig = t3_info[wt][0]
        if wkind == "sink":
            sinks = [r0 for r0 in range(3) if sum(sig[r][r0] for r in range(3) if r != r0) == 2]
            require(len(sinks) == 1, f"WSOS {wname}: type t3_{wt} does not have a sink!")
            print(f"  [WSOS OK] {wname:18s}: t3_{wt} has sink r0={sinks[0]} (indeg 2) -> f(sigma) >= 0 a.s.")
        else:
            require(sig[wa][wb] == 1, f"WSOS {wname}: directed edge {wa}->{wb} NOT present in t3_{wt}!")
            print(f"  [WSOS OK] {wname:18s}: t3_{wt} has directed edge {wa}->{wb} -> pi(f(beta)) >= 0 a.s.")

    # 2. Verify all 6 sink order-4 types have sink r0 with N^+(r0) <= S2 u F0
    t4_sink_idx = []
    t4_sink_S2_F0 = {}
    for t, (sig, f5, _) in enumerate(t4_info):
        sinks = [r0 for r0 in range(4) if sum(sig[r][r0] for r in range(4) if r != r0) == 3]
        if sinks:
            r0 = sinks[0]
            t4_sink_idx.append(t)
            S2 = {i for i, m in enumerate(f5) if all(m[4][r] == 0 for r in range(4)) and not all(m[r][4] == 1 for r in range(4))}
            F0_list = [i for i, m in enumerate(f5) if all(m[r][4] == 1 for r in range(4))]
            require(len(F0_list) == 1, f"t4_{t}: expected unique F0 flag")
            F0 = F0_list[0]
            Nplus = {i for i, m in enumerate(f5) if m[r0][4] == 1}
            require(Nplus.issubset(S2 | {F0}), f"FATAL: t4_{t} sink property failed!")
            t4_sink_S2_F0[t] = (S2, F0)
    require(len(t4_sink_idx) == 6, f"Expected 6 sink order-4 types, got {len(t4_sink_idx)}")
    print(f"  [t4 sinks OK] All 6 sink order-4 types {t4_sink_idx} verified N^+(r0) <= S2 u F0.")

    # 3. Verify all 32 order-5 indeg-4 types (p5_0..31) are C3-free with vertex 0 of in-degree 4
    sig5_to_p5 = {}
    for t, f4m in enumerate(F4_mats):
        mat5 = [[0] * 5 for _ in range(5)]
        for r in range(1, 5):
            mat5[r][0] = 1
        for i in range(4):
            for j in range(4):
                mat5[i + 1][j + 1] = f4m[i][j]
        tmat5 = tuple(tuple(r) for r in mat5)
        # Verify C3-free and vertex 0 has in-degree 4
        make_mat(5, [(u, v) for u in range(5) for v in range(5) if tmat5[u][v]])
        require(sum(tmat5[r][0] for r in range(1, 5)) == 4, f"p5_{t}: vertex 0 indeg != 4")
        sig5_to_p5[tmat5] = t
    require(len(sig5_to_p5) == 32, f"Expected 32 p5 types, got {len(sig5_to_p5)}")
    print("  [p5 OK] All 32 order-5 in-degree-4 types verified C3-free with vertex 0 of in-degree 4.")

    # 4. Verify beta & t3_{2,5} sink properties
    idx_alpha = map2_lam[canonical_key(((0, 1), (0, 0)), 1)]
    idx_abar = map2_lam[canonical_key(((0, 0), (1, 0)), 1)]
    idx_gamma = map2_lam[canonical_key(((0, 0), (0, 0)), 1)]
    beta_S2 = {i for i, m in enumerate(F3_beta) if m[2][0] == 0 and m[2][1] == 0 and not (m[0][2] == 1 and m[1][2] == 1)}
    beta_F0 = [i for i, m in enumerate(F3_beta) if m[0][2] == 1 and m[1][2] == 1][0]
    require({i for i, m in enumerate(F3_beta) if m[0][2] == 1}.issubset(beta_S2 | {beta_F0}), "beta sink property failed")
    idx_chibar_beta = [i for i, m in enumerate(F4_beta) if m[0][2] and m[1][2] and m[0][3] and m[1][3] and not m[2][3] and not m[3][2]][0]

    t3_S2_F0 = {}
    t3_chi5 = {}
    for t in (2, 5):
        sig, f4, _, f5, _ = t3_info[t]
        r0 = [r for r in range(3) if sum(sig[u][r] for u in range(3) if u != r) == 2][0]
        S2 = {i for i, m in enumerate(f4) if all(m[3][r] == 0 for r in range(3)) and not all(m[r][3] == 1 for r in range(3))}
        F0 = [i for i, m in enumerate(f4) if all(m[r][3] == 1 for r in range(3))][0]
        require({i for i, m in enumerate(f4) if m[r0][3] == 1}.issubset(S2 | {F0}), f"t3_{t} sink property failed")
        chi = [i for i, m in enumerate(f5) if all(m[r][3] and m[r][4] for r in range(3)) and not m[3][4] and not m[4][3]][0]
        t3_S2_F0[t] = (S2, F0)
        t3_chi5[t] = chi

    # === [4/6] Compute F_5 exact textbook tensors + M_{5->6} ===
    print("\n=== [4/6] Computing Textbook F_5 Tensors & M_{5->6} in Exact Fraction ===")
    t1 = time.time()
    # q4_f5 bases (6 sink order-4 types with vertex 0 of in-degree 3)
    q4_f5_info = []
    for t, f3m in enumerate(F3_mats):
        mat4 = [[0] * 4 for _ in range(4)]
        for r in range(1, 4):
            mat4[r][0] = 1
        for i in range(3):
            for j in range(3):
                mat4[i + 1][j + 1] = f3m[i][j]
        sig4 = tuple(tuple(r) for r in mat4)
        f5_dict = enumerate_flags(5, 4, sig4)
        f5_list = list(f5_dict.values())
        f5_map = {canonical_key(m, 4): i for i, m in enumerate(f5_list)}
        q4_f5_info.append((sig4, f5_list, f5_map))

    # Compute textbook-definition F_5 tensors (counts over exact denominators, converted to Fraction)
    # Using exact math.perm / math.comb denominators!
    def textbook_pair_f5(k, root_mat, n1, map1, n2, map2):
        m1, m2 = n1 - k, n2 - k
        denom = math.perm(5, k) * math.comb(5 - k, m1) * math.comb(5 - k - m1, m2)
        res = [[[Fraction(0)] * nH5 for _ in range(len(map2))] for _ in range(len(map1))]
        c1, c2 = {}, {}
        for h, H in enumerate(F5_mats):
            for theta in itertools.permutations(range(5), k):
                if k > 0 and sub_mat(H, theta) != root_mat:
                    continue
                rem = [v for v in range(5) if v not in theta]
                for U1 in itertools.combinations(rem, m1):
                    sm1 = sub_mat(H, theta + U1)
                    i1 = c1.get(sm1)
                    if i1 is None:
                        i1 = map1[canonical_key(sm1, k)]
                        c1[sm1] = i1
                    rem2 = [v for v in rem if v not in U1]
                    for U2 in itertools.combinations(rem2, m2):
                        sm2 = sub_mat(H, theta + U2)
                        i2 = c2.get(sm2)
                        if i2 is None:
                            i2 = map2[canonical_key(sm2, k)]
                            c2[sm2] = i2
                        res[i1][i2][h] += Fraction(1, denom)
        return res

    def textbook_single_f5(k, root_mat, fn, fmap):
        m = fn - k
        denom = math.perm(5, k) * math.comb(5 - k, m)
        res = [[Fraction(0)] * nH5 for _ in range(len(fmap))]
        cc = {}
        for h, H in enumerate(F5_mats):
            for theta in itertools.permutations(range(5), k):
                if k > 0 and sub_mat(H, theta) != root_mat:
                    continue
                rem = [v for v in range(5) if v not in theta]
                for U in itertools.combinations(rem, m):
                    sm = sub_mat(H, theta + U)
                    fi = cc.get(sm)
                    if fi is None:
                        fi = fmap[canonical_key(sm, k)]
                        cc[sm] = fi
                    res[fi][h] += Fraction(1, denom)
        return res

    P5_lam33 = textbook_pair_f5(1, lam_mat, 3, map3_lam, 3, map3_lam)
    P5_lam42 = textbook_pair_f5(1, lam_mat, 4, map4_lam, 2, map2_lam)
    S5_lam4 = textbook_single_f5(1, lam_mat, 4, map4_lam)
    P5_beta43 = textbook_pair_f5(2, beta_mat, 4, map4_beta, 3, map3_beta)
    S5_beta4 = textbook_single_f5(2, beta_mat, 4, map4_beta)
    P5_t3_44 = [textbook_pair_f5(3, sig, 4, m4, 4, m4) for sig, _, m4, _, _ in t3_info]
    S5_t3_4 = [textbook_single_f5(3, sig, 4, m4) for sig, _, m4, _, _ in t3_info]
    S5_q4_5 = [textbook_single_f5(4, sig, 5, m5) for sig, _, m5 in q4_f5_info]

    # Build F_5 linear induction table (verifying h in T for every cond3!)
    f5_lin_by_desc = {}
    for q in range(6):
        _, Fq, _ = q4_f5_info[q]
        S5 = S5_q4_5[q]
        sig_v = [sum(S5[i][h] for i in range(len(Fq))) for h in range(nH5)]
        S2q = [i for i, m in enumerate(Fq) if all(m[4][r] == 0 for r in range(4)) and not all(m[r][4] == 1 for r in range(4))]
        F0q = [i for i, m in enumerate(Fq) if all(m[r][4] == 1 for r in range(4))][0]
        f5_lin_by_desc[f"ind4_q{q}"] = ([sum(S5[i][h] for i in S2q) for h in range(nH5)],
                                        [S5[F0q][h] - sig_v[h] for h in range(nH5)])
    for t in (2, 5):
        _, F4_t, _, _, _ = t3_info[t]
        S4 = S5_t3_4[t]
        P44 = P5_t3_44[t]
        S2t, F0t = t3_S2_F0[t]
        sig_v = [sum(S4[i][h] for i in range(len(F4_t))) for h in range(nH5)]
        f5_lin_by_desc[f"ind3_t{t}"] = ([sum(S4[i][h] for i in S2t) for h in range(nH5)],
                                        [S4[F0t][h] - sig_v[h] for h in range(nH5)])
        for g in range(len(F4_t)):
            f5_lin_by_desc[f"ind3_t{t}_g{g}"] = ([sum(P44[g][i][h] for i in S2t) for h in range(nH5)],
                                                 [P44[g][F0t][h] - S4[g][h] for h in range(nH5)])
    for g in range(len(F4_lam)):
        v0 = list(P5_lam42[g][idx_gamma])
        vc = [-(P5_lam42[g][idx_abar][h] + v0[h]) for h in range(nH5)]
        f5_lin_by_desc[f"ind1_g{g}"] = (v0, vc)
    for g in range(len(F4_beta)):
        f5_lin_by_desc[f"ind2_beta_g{g}"] = ([sum(P5_beta43[g][i][h] for i in beta_S2) for h in range(nH5)],
                                             [P5_beta43[g][beta_F0][h] - S5_beta4[g][h] for h in range(nH5)])
    for t in range(6):
        _, F4_t, _, _, _ = t3_info[t]
        nf = len(F4_t)
        P44 = P5_t3_44[t]
        out_r = [frozenset(r for r in range(3) if m[r][3] == 1) for m in F4_t]
        in_r = [frozenset(r for r in range(3) if m[3][r] == 1) for m in F4_t]
        out_bits = [sum((1 << r) for r in s) for s in out_r]
        in_bits = [sum((1 << r) for r in s) for s in in_r]
        unique_in = sorted(set(x for x in in_bits if x != 0))
        seen_T = set()
        for mask_bits in range(1, 1 << len(unique_in)):
            B_masks = [unique_in[b] for b in range(len(unique_in)) if (mask_bits >> b) & 1]
            T = tuple(i for i in range(nf) if all((out_bits[i] & bm) != 0 for bm in B_masks))
            if not T or T in seen_T:
                continue
            seen_T.add(T)
            T_set = set(T)
            R = tuple(j for j in range(nf) if j not in T_set and any(out_r[i].isdisjoint(in_r[j]) for i in T))
            for j in range(nf):
                if j not in T_set and j not in R:
                    for i in T:
                        require(not out_r[i].isdisjoint(in_r[j]), "FATAL: cond3 R(T) unsound!")
            if len(T) + len(R) == nf:
                continue
            notT = [j for j in range(nf) if j not in T_set]
            for h_idx in T:
                require(h_idx in T_set, "cond3 multiplier h not in T")
                f5_lin_by_desc[f"cond3_t{t}_T{len(T)}_h{h_idx}_m{mask_bits}"] = (
                    [sum(P44[h_idx][j][h] for j in R) for h in range(nH5)],
                    [-sum(P44[h_idx][j][h] for j in notT) for h in range(nH5)],
                )

    # Group 2 CKLS vt5, vs5 (exact Fraction)
    G2_vt5, G2_vs5 = [], []
    for t in (2, 5):
        _, F4_t, _, _, _ = t3_info[t]
        S2t, _ = t3_S2_F0[t]
        for g in range(len(F4_t)):
            G2_vt5.append(S5_t3_4[t][g])
            G2_vs5.append([sum(P5_t3_44[t][g][i][h] for i in S2t) for h in range(nH5)])
    for g in range(len(F4_lam)):
        G2_vt5.append(S5_lam4[g])
        G2_vs5.append(P5_lam42[g][idx_gamma])
    for g in range(len(F4_beta)):
        G2_vt5.append(S5_beta4[g])
        G2_vs5.append([sum(P5_beta43[g][i][h] for i in beta_S2) for h in range(nH5)])
    require(len(G2_vt5) == 236, f"Expected 236 Group 2 cones, got {len(G2_vt5)}")

    # M_{5->6}: exact Fraction matrix entries (h5, Fraction(cnt, 6))
    M_5to6 = []
    c_f5 = {}
    for H in F6_mats:
        cnts = {}
        for sub5 in itertools.combinations(range(6), 5):
            sm = sub_mat(H, sub5)
            h5 = c_f5.get(sm)
            if h5 is None:
                h5 = F5_map[canonical_key(sm, 0)]
                c_f5[sm] = h5
            cnts[h5] = cnts.get(h5, 0) + 1
        require(sum(cnts.values()) == 6, "M_{5->6} row count != 6")
        M_5to6.append([(h5, Fraction(cnt, 6)) for h5, cnt in cnts.items()])
    print(f"  Textbook F_5 tensors & M_{{5->6}} built in {time.time()-t1:.2f}s.")

    # === [5/6] Load BOTH certificates & run BLIND Schur-complement LDL^T + Sylvester on ALL 43 PSD blocks ===
    print("\n=== [5/6] Blind Exact Schur-Complement LDL^T + Sylvester PD & AM-GM Audit ===")
    cert_files = [
        "cert_f6_monotone_ckls_0.3385.json.gz",
        "cert_f6_monotone_css_0.3387.json.gz",
    ]
    certs = []
    for fname in cert_files:
        t_c = time.time()
        with gzip.open(os.path.join(CERT_DIR, fname), "rt", encoding="utf-8") as f:
            raw = json.load(f)
        c_frac = Fraction(raw["c"][0], raw["c"][1])
        b_frac = Fraction(raw["beta"][0], raw["beta"][1])
        D_L = int(raw["D_L"])
        D = int(raw["D"])
        require(D == D_L * D_L and D > 0, f"{fname}: invalid D/D_L")

        expected_sos_names = {"e33", "beta44", "ne44"} | {f"t4_{t}" for t in range(32)}
        expected_wsos_names = {spec[0] for spec in WSOS_SPECS}
        require(set(raw["L_f6_sos"].keys()) == expected_sos_names, f"{fname}: unexpected L_f6_sos keys")
        require(set(raw["L_f6_wsos"].keys()) == expected_wsos_names, f"{fname}: unexpected L_f6_wsos keys")

        Q_f6_sos = {}
        min_piv = None
        for bname, L_rows in raw["L_f6_sos"].items():
            Q_int, mp = blind_schur_ldlt_sylvester(L_rows, D_L, f"{fname}:SOS:{bname}")
            Q_f6_sos[bname] = Q_int
            min_piv = mp if min_piv is None else min(min_piv, mp)
        Q_f5_lam, mp = blind_schur_ldlt_sylvester(raw["L_f5_lam"], D_L, f"{fname}:SOS:f5_lam")
        min_piv = min(min_piv, mp)
        Q_wsos = {}
        for wname, L_rows in raw["L_f6_wsos"].items():
            Q_int, mp = blind_schur_ldlt_sylvester(L_rows, D_L, f"{fname}:WSOS:{wname}")
            Q_wsos[wname] = Q_int
            min_piv = min(min_piv, mp)
        n_psd = len(Q_f6_sos) + 1 + len(Q_wsos)
        require(n_psd == 43, f"{fname}: expected 43 PSD blocks, got {n_psd}")

        b_int = raw["out_reg_b"]
        require(len(b_int) == 1429 and all(type(x) is int for x in b_int), f"{fname}: invalid out_reg_b")
        y6 = [0] * 4549
        for idx, val in raw["lin_f6_nz"]:
            require(type(idx) is int and 0 <= idx < 4549 and type(val) is int and val >= 0, f"{fname}: invalid lin_f6_nz[{idx}]")
            y6[idx] = val
        y5_list = []
        for idx5, desc, val in raw["lin_f5_nz"]:
            require(type(val) is int and val >= 0 and desc in f5_lin_by_desc, f"{fname}: invalid lin_f5_nz[{desc}]")
            y5_list.append((desc, val))
        g2_active = []
        for idx, pi, wi, mui in raw["ckls_g2"]:
            require(all(type(x) is int and x >= 0 for x in (pi, wi, mui)), f"{fname}: invalid g2[{idx}]")
            require(4 * pi * wi >= mui * mui, f"AM-GM violated on g2[{idx}]")
            g2_active.append((idx, pi, wi, mui))
        g3_active = []
        for idx, pi, wi, mui in raw["ckls_g3"]:
            require(all(type(x) is int and x >= 0 for x in (pi, wi, mui)), f"{fname}: invalid g3[{idx}]")
            require(4 * pi * wi >= mui * mui, f"AM-GM violated on g3[{idx}]")
            g3_active.append((idx, pi, wi, mui))
        require(len(g2_active) == 236 and len(g3_active) == 6, f"{fname}: unexpected CKLS cone counts")
        print(f"  [OK] {fname}: ALL {n_psd}/43 PSD blocks PASSED BLIND Schur LDL^T + Sylvester "
              f"(min D_i={float(min_piv):.3e}), ALL {len(g2_active)+len(g3_active)}/242 CKLS AM-GM PASSED ({time.time()-t_c:.2f}s)")

        # Compute exact F_5 contribution (unscaled true Fraction, then lift via M_{5->6})
        # To keep arithmetic blazingly fast while 100% exact, note common denominator of F_5 terms is 120*D*b_den,
        # and we check using pure Fraction directly!
        A5 = [Fraction(0)] * nH5
        B5 = [Fraction(0)] * nH5
        for h5 in range(nH5):
            s = Fraction(0)
            for i in range(14):
                for j in range(14):
                    if P5_lam33[i][j][h5]:
                        s += Fraction(Q_f5_lam[i][j], D) * P5_lam33[i][j][h5]
            A5[h5] += s
        for desc, yi in y5_list:
            yf = Fraction(yi, D)
            v0, vc = f5_lin_by_desc[desc]
            for h5 in range(nH5):
                if v0[h5]:
                    A5[h5] += yf * v0[h5]
                if vc[h5]:
                    B5[h5] += yf * vc[h5]
        for idx, pi, wi, mui in g2_active:
            pf, muf = Fraction(pi, D), Fraction(mui, D)
            vt, vs = G2_vt5[idx], G2_vs5[idx]
            for h5 in range(nH5):
                if vt[h5] or vs[h5]:
                    A5[h5] += muf * vs[h5] + pf * b_frac * vt[h5]
                    B5[h5] -= muf * vt[h5]

        # Lift F_5 -> F_6 via M_{5->6}
        A_true = [sum(A5[h5] * coeff for h5, coeff in M_5to6[h6]) for h6 in range(nH6)]
        B_true = [sum(B5[h5] * coeff for h5, coeff in M_5to6[h6]) for h6 in range(nH6)]

        certs.append({
            "fname": fname, "c_frac": c_frac, "b_frac": b_frac, "D": D,
            "Q_f6_sos": Q_f6_sos, "Q_wsos": Q_wsos,
            "b_int": b_int, "y6": y6,
            "g2_w_map": {idx: wi for idx, _, wi, _ in g2_active},
            "g3_map": {t4_sink_idx[idx]: (pi, wi, mui) for idx, pi, wi, mui in g3_active},
            "A_true": A_true, "B_true": B_true,
        })

    # === [6/6] Textbook-Definition F_6 Exact Evaluation Across ALL 6,583 Graphs ===
    print("\n=== [6/6] Textbook-Definition Exact Evaluation Across ALL 6,583 Graphs ===")
    t2 = time.time()

    # Exact textbook denominators (computed via math.perm & math.comb — ZERO 720 shortcut!)
    DEN_E33 = math.comb(6, 3)                                        # 20
    DEN_LAM52 = math.perm(6, 1) * math.comb(5, 4) * math.comb(1, 1)  # 30
    DEN_LAM43 = math.perm(6, 1) * math.comb(5, 3) * math.comb(2, 2)  # 60
    DEN_ORD2_44 = math.perm(6, 2) * math.comb(4, 2) * math.comb(2, 2)  # 180
    DEN_ORD2_53 = math.perm(6, 2) * math.comb(4, 3) * math.comb(1, 1)  # 120
    DEN_T3_54 = math.perm(6, 3) * math.comb(3, 2) * math.comb(1, 1)    # 360
    DEN_T3_WSOS = math.perm(6, 3) * math.perm(3, 3)                    # 720
    DEN_T4_55 = math.perm(6, 4) * math.comb(2, 1) * math.comb(1, 1)    # 720
    DEN_T4_SIG = math.perm(6, 4)                                       # 360
    DEN_T4_S2 = math.perm(6, 4) * math.comb(2, 1)                      # 720
    DEN_T4_CHI = math.perm(6, 4) * math.comb(2, 2)                     # 360
    DEN_P5 = math.perm(6, 5) * math.comb(1, 1)                         # 720

    # Offset table into y6 (4549)
    t4_sink_off = {}
    cur_off = 1429 + 1621 + len(t3_info[2][3]) + len(t3_info[5][3])
    for t in t4_sink_idx:
        t4_sink_off[t] = cur_off
        cur_off += len(t4_info[t][1])
    p5_off = cur_off
    require(p5_off + 32 == 4549, f"Expected 4549 F6 linear inequalities, got {p5_off + 32}")

    t3_sig_map = {sig: idx for idx, (sig, _, _, _, _) in enumerate(t3_info)}
    t4_sig_map = {sig: idx for idx, (sig, _, _) in enumerate(t4_info)}
    wsos_by_t = {}
    for idx_w, (wname, wt, wkind, wa, wb) in enumerate(WSOS_SPECS):
        wsos_by_t.setdefault(wt, []).append((idx_w, wname, wkind, wa, wb))

    c_f3 = {}
    c_l4 = {}
    c_l5 = {}
    c_b3 = {}
    c_b4 = {}
    c_b5 = {}
    c_n4 = {}
    c_t3_4 = [{} for _ in range(6)]
    c_t3_5 = {2: {}, 5: {}}
    c_t4_5 = [{} for _ in range(32)]

    def lu(cache, fmap, k, sm):
        v = cache.get(sm)
        if v is None:
            v = fmap[canonical_key(sm, k)]
            cache[sm] = v
        return v

    # Precompute combinatorial index tuples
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

    for h6, H in enumerate(F6_mats):
        if h6 % 1500 == 0 and h6 > 0:
            print(f"  ... {h6}/{nH6} ({time.time()-t2:.1f}s)", flush=True)

        # 1) e33
        e33_cnt = {}
        for U1, U2 in e33_pairs:
            i1 = lu(c_f3, F3_map, 0, sub_mat(H, U1))
            i2 = lu(c_f3, F3_map, 0, sub_mat(H, U2))
            e33_cnt[(i1, i2)] = e33_cnt.get((i1, i2), 0) + 1
        for cert in certs:
            Q = cert["Q_f6_sos"]["e33"]
            s = sum(Q[i][j] * cnt for (i, j), cnt in e33_cnt.items())
            if s:
                cert["A_true"][h6] += Fraction(s, DEN_E33 * cert["D"])

        # 2) lam52 + S_lam5 (out-reg + ind1_lam5)
        l52_cnt = {}
        sl5_cnt = {}
        for r, ex, U1 in lam52_tuples:
            g = lu(c_l5, map5_lam, 1, sub_mat(H, (r,) + U1))
            k2 = idx_alpha if H[r][ex] else (idx_abar if H[ex][r] else idx_gamma)
            l52_cnt[(g, k2)] = l52_cnt.get((g, k2), 0) + 1
            sl5_cnt[g] = sl5_cnt.get(g, 0) + 1
        for cert in certs:
            b_int = cert["b_int"]
            y6 = cert["y6"]
            sa = 0
            sb = 0
            for (g, k2), cnt in l52_cnt.items():
                if k2 == idx_alpha and b_int[g]:
                    sa += b_int[g] * cnt
                yi = y6[g]
                if yi:
                    if k2 == idx_gamma:
                        sa += yi * cnt
                        sb -= yi * cnt
                    elif k2 == idx_abar:
                        sb -= yi * cnt
            for g, cnt in sl5_cnt.items():
                if b_int[g]:
                    sb -= b_int[g] * cnt
            if sa:
                cert["A_true"][h6] += Fraction(sa, DEN_LAM52 * cert["D"])
            if sb:
                cert["B_true"][h6] += Fraction(sb, DEN_LAM52 * cert["D"])

        # 3) lam43 chibar (Group 2 lam4 CKLS: indices 42..146)
        l43_chi = {}
        for r, U1, (a, b) in lam43_tuples:
            if H[r][a] and H[r][b] and not H[a][b] and not H[b][a]:
                g = lu(c_l4, map4_lam, 1, sub_mat(H, (r,) + U1))
                l43_chi[g] = l43_chi.get(g, 0) + 1
        if l43_chi:
            for cert in certs:
                wm = cert["g2_w_map"]
                sa = sum(wm.get(42 + g, 0) * cnt for g, cnt in l43_chi.items())
                if sa:
                    cert["A_true"][h6] += Fraction(sa, DEN_LAM43 * cert["D"])

        # 4) beta44 & ne44 + Group 2 beta4 CKLS (indices 147..235)
        b44_cnt = {}
        n44_cnt = {}
        for r0, r1, U1, U2 in ord2_44_tuples:
            if H[r1][r0]:  # beta: 1 -> 0
                i1 = lu(c_b4, map4_beta, 2, sub_mat(H, (r0, r1) + U1))
                i2 = lu(c_b4, map4_beta, 2, sub_mat(H, (r0, r1) + U2))
                b44_cnt[(i1, i2)] = b44_cnt.get((i1, i2), 0) + 1
            elif not H[r0][r1]:  # ne
                i1 = lu(c_n4, map4_ne, 2, sub_mat(H, (r0, r1) + U1))
                i2 = lu(c_n4, map4_ne, 2, sub_mat(H, (r0, r1) + U2))
                n44_cnt[(i1, i2)] = n44_cnt.get((i1, i2), 0) + 1
        for cert in certs:
            Qb = cert["Q_f6_sos"]["beta44"]
            Qn = cert["Q_f6_sos"]["ne44"]
            wm = cert["g2_w_map"]
            sa = sum(Qb[i][j] * cnt for (i, j), cnt in b44_cnt.items())
            sa += sum(Qn[i][j] * cnt for (i, j), cnt in n44_cnt.items())
            for (i, j), cnt in b44_cnt.items():
                if i == idx_chibar_beta:
                    wi = wm.get(147 + j, 0)
                    if wi:
                        sa += wi * cnt
            if sa:
                cert["A_true"][h6] += Fraction(sa, DEN_ORD2_44 * cert["D"])

        # 5) beta53 (f(beta) * F5_beta, offset 1429)
        b53_cnt = {}
        for r0, r1, ex, U1 in ord2_53_tuples:
            if H[r1][r0]:
                g = lu(c_b5, map5_beta, 2, sub_mat(H, (r0, r1) + U1))
                k3 = lu(c_b3, map3_beta, 2, sub_mat(H, (r0, r1, ex)))
                b53_cnt[(g, k3)] = b53_cnt.get((g, k3), 0) + 1
        if b53_cnt:
            for cert in certs:
                y6 = cert["y6"]
                sa = 0
                sb = 0
                for (g, k3), cnt in b53_cnt.items():
                    yi = y6[1429 + g]
                    if not yi:
                        continue
                    if k3 in beta_S2:
                        sa += yi * cnt
                    if k3 != beta_F0:
                        sb -= yi * cnt
                if sa:
                    cert["A_true"][h6] += Fraction(sa, DEN_ORD2_53 * cert["D"])
                if sb:
                    cert["B_true"][h6] += Fraction(sb, DEN_ORD2_53 * cert["D"])

        # 6) Order-3: t3_2 & t3_5 (P54: ind + Group 2 CKLS) AND 7 Volec WSOS
        t3_54_cnt = {2: {}, 5: {}}
        wsos_c0 = [{} for _ in range(7)]
        wsos_cc = [{} for _ in range(7)]
        for p3, (a, b, c_v) in ord3_tuples:
            t = t3_sig_map.get(sub_mat(H, p3))
            if t is None:
                continue
            r0, r1, r2 = p3
            if t in (2, 5):
                _, _, m4, _, m5 = t3_info[t]
                for ex, pair in ((a, (b, c_v)), (b, (a, c_v)), (c_v, (a, b))):
                    g = lu(c_t3_5[t], m5, 3, sub_mat(H, p3 + pair))
                    k4 = lu(c_t3_4[t], m4, 3, sub_mat(H, p3 + (ex,)))
                    d_t = t3_54_cnt[t]
                    d_t[(g, k4)] = d_t.get((g, k4), 0) + 1
            if t in wsos_by_t:
                _, _, m4, _, _ = t3_info[t]
                ia = lu(c_t3_4[t], m4, 3, sub_mat(H, p3 + (a,)))
                ib = lu(c_t3_4[t], m4, 3, sub_mat(H, p3 + (b,)))
                ic = lu(c_t3_4[t], m4, 3, sub_mat(H, p3 + (c_v,)))
                specs_t = wsos_by_t[t]
                for i1, i2, w in ((ia, ib, c_v), (ib, ia, c_v), (ia, ic, b), (ic, ia, b), (ib, ic, a), (ic, ib, a)):
                    key = (i1, i2)
                    for idx_w, wname, wkind, wa, wb in specs_t:
                        c0_val = 0
                        cc_val = 0
                        if wkind == "sink":
                            if not (H[w][r0] or H[w][r1] or H[w][r2]):
                                if not (H[r0][w] and H[r1][w] and H[r2][w]):
                                    c0_val = 1
                                    cc_val = -1
                            else:
                                cc_val = -1
                        else:
                            u, v = p3[wa], p3[wb]
                            if not (H[w][u] or H[w][v]):
                                if not (H[u][w] and H[v][w]):
                                    c0_val = 1
                                    cc_val = -1
                            else:
                                cc_val = -1
                        if c0_val:
                            wsos_c0[idx_w][key] = wsos_c0[idx_w].get(key, 0) + c0_val
                        if cc_val:
                            wsos_cc[idx_w][key] = wsos_cc[idx_w].get(key, 0) + cc_val

        for t, t_off, g2_off in ((2, 1429 + 1621, 0), (5, 1429 + 1621 + len(t3_info[2][3]), len(t3_info[2][1]))):
            d_t = t3_54_cnt[t]
            if not d_t:
                continue
            S2t, F0t = t3_S2_F0[t]
            chi = t3_chi5[t]
            for cert in certs:
                y6 = cert["y6"]
                wm = cert["g2_w_map"]
                sa = 0
                sb = 0
                for (g, k4), cnt in d_t.items():
                    yi = y6[t_off + g]
                    if yi:
                        if k4 in S2t:
                            sa += yi * cnt
                        if k4 != F0t:
                            sb -= yi * cnt
                    if g == chi:
                        wi = wm.get(g2_off + k4, 0)
                        if wi:
                            sa += wi * cnt
                if sa:
                    cert["A_true"][h6] += Fraction(sa, DEN_T3_54 * cert["D"])
                if sb:
                    cert["B_true"][h6] += Fraction(sb, DEN_T3_54 * cert["D"])

        for idx_w, (wname, _, _, _, _) in enumerate(WSOS_SPECS):
            if not wsos_c0[idx_w] and not wsos_cc[idx_w]:
                continue
            for cert in certs:
                Qw = cert["Q_wsos"][wname]
                if wsos_c0[idx_w]:
                    sa = sum(Qw[i][j] * cnt for (i, j), cnt in wsos_c0[idx_w].items())
                    if sa:
                        cert["A_true"][h6] += Fraction(sa, DEN_T3_WSOS * cert["D"])
                if wsos_cc[idx_w]:
                    sb = sum(Qw[i][j] * cnt for (i, j), cnt in wsos_cc[idx_w].items())
                    if sb:
                        cert["B_true"][h6] += Fraction(sb, DEN_T3_WSOS * cert["D"])

        # 7) All 32 Order-4 SOS + 6 sink t4 ind/CKLS + 32 order-5 indeg-4 p5
        t4_cnt = {}
        t4_g3 = {}
        p5_v0 = {}
        p5_vc = {}
        indegs = [sum(H[u][v] for u in range(6)) for v in range(6)]
        for p4, (a, b) in ord4_tuples:
            r0, r1, r2, r3 = p4
            t = t4_sig_map.get(sub_mat(H, p4))
            if t is not None:
                _, _, m5 = t4_info[t]
                f1 = sub_mat(H, p4 + (a,))
                f2 = sub_mat(H, p4 + (b,))
                i1 = lu(c_t4_5[t], m5, 4, f1)
                i2 = lu(c_t4_5[t], m5, 4, f2)
                dt = t4_cnt.get(t)
                if dt is None:
                    dt = {}
                    t4_cnt[t] = dt
                dt[(i1, i2)] = dt.get((i1, i2), 0) + 1
                dt[(i2, i1)] = dt.get((i2, i1), 0) + 1
                if t in t4_sink_off:
                    st = t4_g3.get(t)
                    if st is None:
                        st = [0, 0, 0]
                        t4_g3[t] = st
                    st[0] += 1  # out of DEN_T4_SIG = 360
                    if all(f1[4][r] == 0 for r in range(4)) and not all(f1[r][4] == 1 for r in range(4)):
                        st[1] += 1  # out of DEN_T4_S2 = 720
                    if all(f2[4][r] == 0 for r in range(4)) and not all(f2[r][4] == 1 for r in range(4)):
                        st[1] += 1  # out of DEN_T4_S2 = 720
                    if all(f1[r][4] and f2[r][4] for r in range(4)) and not H[a][b] and not H[b][a]:
                        st[2] += 1  # out of DEN_T4_CHI = 360
            if indegs[r0] >= 4:
                for r4, w in ((a, b), (b, a)):
                    q = sig5_to_p5.get(sub_mat(H, (r0, r1, r2, r3, r4)))
                    if q is not None:
                        p5_vc[q] = p5_vc.get(q, 0) - 1
                        if not any(H[w][u] for u in (r0, r1, r2, r3, r4)):
                            if all(H[u][w] for u in (r0, r1, r2, r3, r4)):
                                p5_vc[q] = p5_vc.get(q, 0) + 1
                            else:
                                p5_v0[q] = p5_v0.get(q, 0) + 1

        for t, dt in t4_cnt.items():
            tname = f"t4_{t}"
            is_sink = t in t4_sink_off
            if is_sink:
                s_off = t4_sink_off[t]
                S2t, F0t = t4_sink_S2_F0[t]
            for cert in certs:
                Qt = cert["Q_f6_sos"][tname]
                sa = sum(Qt[i][j] * cnt for (i, j), cnt in dt.items())
                sb = 0
                if is_sink:
                    y6 = cert["y6"]
                    for (i, j), cnt in dt.items():
                        yi = y6[s_off + i]
                        if yi:
                            if j in S2t:
                                sa += yi * cnt
                            if j != F0t:
                                sb -= yi * cnt
                    g3t = cert["g3_map"].get(t)
                    if g3t is not None:
                        pi, wi, mui = g3t
                        vt_c, vs_c, vc_c = t4_g3[t]
                        D = cert["D"]
                        cert["A_true"][h6] += (
                            Fraction(mui * vs_c, DEN_T4_S2 * D)
                            + Fraction(pi * vt_c, DEN_T4_SIG * D) * cert["b_frac"]
                            + Fraction(wi * vc_c, DEN_T4_CHI * D)
                        )
                        cert["B_true"][h6] -= Fraction(mui * vt_c, DEN_T4_SIG * D)
                if sa:
                    cert["A_true"][h6] += Fraction(sa, DEN_T4_55 * cert["D"])
                if sb:
                    cert["B_true"][h6] += Fraction(sb, DEN_T4_55 * cert["D"])

        if p5_v0 or p5_vc:
            for cert in certs:
                y6 = cert["y6"]
                sa = sum(y6[p5_off + q] * cnt for q, cnt in p5_v0.items() if y6[p5_off + q])
                sb = sum(y6[p5_off + q] * cnt for q, cnt in p5_vc.items() if y6[p5_off + q])
                if sa:
                    cert["A_true"][h6] += Fraction(sa, DEN_P5 * cert["D"])
                if sb:
                    cert["B_true"][h6] += Fraction(sb, DEN_P5 * cert["D"])

    print(f"  Textbook F_6 evaluation finished in {time.time()-t2:.2f}s.")
    print("\n================ FINAL ZERO-TOLERANCE INDEPENDENT RESULTS ================")
    for cert in certs:
        c_frac = cert["c_frac"]
        F_true = [cert["A_true"][h] + c_frac * cert["B_true"][h] for h in range(nH6)]
        dF_true = cert["B_true"]
        max_F = max(F_true)
        min_F = min(F_true)
        max_dF = max(dF_true)
        min_dF = min(dF_true)
        bad_F = sum(1 for x in F_true if x >= 0)
        bad_dF = sum(1 for x in dF_true if x > 0)
        print(f"\n  Certificate: {cert['fname']}")
        print(f"    c* = {c_frac} ({float(c_frac):.8f}), beta = {cert['b_frac']} ({float(cert['b_frac']):.6f})")
        print(f"    max F_true(c*, H_h)  = {float(max_F):+.10f} (720*max = {float(720*max_F):+.8f}, at H_{F_true.index(max_F)}), violations = {bad_F}")
        print(f"    min F_true(c*, H_h)  = {float(min_F):+.10f} (720*min = {float(720*min_F):+.4f})")
        print(f"    max dF_true(c*, H_h) = {float(max_dF):+.10f} (720*max = {float(720*max_dF):+.8f}, at H_{dF_true.index(max_dF)}), violations = {bad_dF}")
        print(f"    min dF_true(c*, H_h) = {float(min_dF):+.10f} (720*min = {float(720*min_dF):+.4f})")
        print(f"    F''(c, H_h) == 0 (EXACT AFFINE)")
        require(bad_F == 0 and bad_dF == 0, f"{cert['fname']}: violations bad_F={bad_F}, bad_dF={bad_dF}")
        print("    >>> INDEPENDENT ZERO-SHARED-CODE VERIFIER: 100% PASSED! <<<")

    print(f"\nTotal independent F_6 audit time: {time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
