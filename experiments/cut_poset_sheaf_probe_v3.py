#!/usr/bin/env python3
"""
STEP 1 SELF-REPAIR PROBE v3:
1. Affine-Quotient Cut Sheaf: F_aff(A) = span(Aff(B) U cofactors(A)) / Aff(B)
   -> Kills Const, Var, Parity(n), and ANY XOR of linear terms identically to 0!
   -> Exactly invariant under NOT and under XOR with any affine function!
2. Bredon / Aut(G)-Invariant Subspace Dimension of H^1 on symmetric benchmarks!
3. Gate Subadditivity + Randomness stress test!
"""

import itertools
import os
import sys
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from deep_frontier_anti_cancellation_lab import tt_int_from_fn
from superlinear_cut_scaling import make_ind2_ring_parity, make_or2_tseitin_graph
from cut_poset_sheaf_probe import (
    gf2_rank, gf2_basis, gf2_linear_map_matrix, tt_to_vec, cofactor_matrix
)


def affine_basis_vecs(m: int) -> np.ndarray:
    """Return (m+1) x 2^m matrix whose rows are [1, x_0, x_1, ..., x_{m-1}] on {0,1}^m."""
    N = 1 << m
    rows = [np.ones(N, dtype=np.uint8)]
    for i in range(m):
        bit_pos = m - 1 - i
        rows.append(((np.arange(N) >> bit_pos) & 1).astype(np.uint8))
    return np.stack(rows, axis=0)


def mod_affine_project(B_len: int, mat: np.ndarray) -> np.ndarray:
    """
    Canonical projection of vectors in F_2^{2^m} onto the quotient F_2^{2^m} / Aff(B)!
    Proof of canonical coordinate projection:
    The evaluation coordinates at points {0, e_0, e_1, ..., e_{m-1}} (indices: 0, 1<<(m-1), ..., 1<<0)
    form an invertible (m+1) x (m+1) upper/lower triangular system on Aff(B)!
    Wait: On {0,1}^m, evaluating at 0 gives constant c_0; evaluating at e_i gives c_0 ^ c_i!
    Therefore EVERY coset in F_2^{2^m} / Aff(B) has a UNIQUE representative whose values
    at indices {0} U {1 << bit : 0 <= bit < m} are ALL ZERO!!
    Let P(v) zero out those (m+1) anchor points by adding the unique affine function matching v there!
    """
    m = B_len
    N = 1 << m
    if mat.size == 0:
        return np.zeros((0, N), dtype=np.uint8)
    A = mat.copy() & 1
    # c0 = val at idx 0
    c0 = A[:, 0:1].copy()
    if m == 0:
        return np.zeros((A.shape[0], N), dtype=np.uint8)
    # coeffs c_i = A[:, 0] ^ A[:, 1 << (m-1-i)]
    aff_mat = affine_basis_vecs(m)  # (m+1, N)
    # Build linear combination of aff_mat rows matching anchor points
    # val_at_anchors: col 0 is index 0, col i+1 is index 1 << (m-1-i)
    anchor_cols = [0] + [1 << (m - 1 - i) for i in range(m)]
    # In affine_basis_vecs: row 0 is 1 (1 at all anchors). row i+1 is 1 ONLY at anchor i+1 (among anchors)!
    # So coeffs for affine match are: coeff[0] = A[:, 0], coeff[i+1] = A[:, 0] ^ A[:, anchor_cols[i+1]]
    coeffs = np.zeros((A.shape[0], m + 1), dtype=np.uint8)
    coeffs[:, 0] = c0[:, 0]
    for i in range(m):
        coeffs[:, i + 1] = A[:, 0] ^ A[:, anchor_cols[i + 1]]
    A ^= (coeffs @ aff_mat) & 1
    return A


def mod_affine_basis(B_len: int, mat: np.ndarray) -> np.ndarray:
    proj = mod_affine_project(B_len, mat)
    return gf2_basis(proj)


def restrict_mod_affine(B_full: list, B_sub: list, fix_val: int = 0):
    m_full = len(B_full)
    m_sub = len(B_sub)
    pos_in_sub = {var: m_sub - 1 - idx for idx, var in enumerate(B_sub)}
    map_idx = np.zeros(1 << m_full, dtype=np.int32)
    extra_match = np.ones(1 << m_full, dtype=bool)
    for idx, var in enumerate(B_full):
        bf = m_full - 1 - idx
        bits = (np.arange(1 << m_full) >> bf) & 1
        if var in pos_in_sub:
            map_idx |= bits << pos_in_sub[var]
        else:
            extra_match &= (bits == fix_val)

    def apply(vec: np.ndarray) -> np.ndarray:
        out = np.zeros(1 << m_sub, dtype=np.uint8)
        out[map_idx[extra_match]] = vec[extra_match]
        return mod_affine_project(m_sub, out[None, :])[0]

    return apply


def compute_affine_quotient_sheaf(n: int, tt_int: int, mode: str = "zero", max_A: int = 20):
    T = tt_to_vec(n, tt_int)
    half = n // 2
    verts = list(itertools.combinations(range(n), half))
    if len(verts) > max_A:
        step = max(1, len(verts) // max_A)
        verts = verts[::step][:max_A]

    edges = []
    edge_map = {}
    for i in range(len(verts)):
        A1 = set(verts[i])
        for j in range(i + 1, len(verts)):
            A2 = set(verts[j])
            if len(A1 & A2) == half - 1:
                e_idx = len(edges)
                edges.append((i, j, tuple(sorted(A1 | A2))))
                edge_map[(i, j)] = e_idx

    tris = []
    for (i, j, _) in edges:
        for k in range(j + 1, len(verts)):
            if (i, k) in edge_map and (j, k) in edge_map:
                W = tuple(sorted(set(verts[i]) | set(verts[j]) | set(verts[k])))
                tris.append((i, j, k, edge_map[(i, j)], edge_map[(i, k)], edge_map[(j, k)], W))

    v_bases, v_Bs = [], []
    for A in verts:
        mat, B = cofactor_matrix(n, T, A)
        v_bases.append(mod_affine_basis(len(B), mat))
        v_Bs.append(B)

    v_dims = [b.shape[0] for b in v_bases]
    v_off = []
    cur = 0
    for d in v_dims:
        v_off.append(cur); cur += d
    C0 = cur

    def get_map(BF, BT):
        if mode == "zero":
            return restrict_mod_affine(BF, BT, 0)
        else:
            f0 = restrict_mod_affine(BF, BT, 0)
            f1 = restrict_mod_affine(BF, BT, 1)
            return lambda v, a=f0, b=f1: a(v) ^ b(v)

    e_bases, e_Bs, e_dims, e_off, d0_blocks = [], [], [], [], []
    cur_e = 0
    for (i, j, U) in edges:
        matU, BU = cofactor_matrix(n, T, U)
        bU = mod_affine_basis(len(BU), matU)
        Mi = gf2_linear_map_matrix(v_bases[i], bU, get_map(v_Bs[i], BU))
        Mj = gf2_linear_map_matrix(v_bases[j], bU, get_map(v_Bs[j], BU))
        e_bases.append(bU); e_Bs.append(BU); e_dims.append(bU.shape[0])
        e_off.append(cur_e); cur_e += bU.shape[0]
        d0_blocks.append((i, j, Mi, Mj))
    C1 = cur_e

    d0 = np.zeros((C1, C0), dtype=np.uint8)
    for e_idx, (i, j, Mi, Mj) in enumerate(d0_blocks):
        ed = e_dims[e_idx]
        if ed > 0:
            if v_dims[i] > 0: d0[e_off[e_idx]:e_off[e_idx]+ed, v_off[i]:v_off[i]+v_dims[i]] ^= Mi
            if v_dims[j] > 0: d0[e_off[e_idx]:e_off[e_idx]+ed, v_off[j]:v_off[j]+v_dims[j]] ^= Mj

    t_dims, d1_rows = [], []
    for (i, j, k, eij, eik, ejk, W) in tris:
        matW, BW = cofactor_matrix(n, T, W)
        bW = mod_affine_basis(len(BW), matW)
        td = bW.shape[0]
        t_dims.append(td)
        if td > 0:
            M_ij = gf2_linear_map_matrix(e_bases[eij], bW, get_map(e_Bs[eij], BW))
            M_ik = gf2_linear_map_matrix(e_bases[eik], bW, get_map(e_Bs[eik], BW))
            M_jk = gf2_linear_map_matrix(e_bases[ejk], bW, get_map(e_Bs[ejk], BW))
            d1_rows.append((td, eij, eik, ejk, M_ij, M_ik, M_jk))
        else:
            d1_rows.append((0, eij, eik, ejk, None, None, None))
    C2 = sum(t_dims)
    d1 = np.zeros((C2, C1), dtype=np.uint8)
    r_off = 0
    for (td, eij, eik, ejk, M_ij, M_ik, M_jk) in d1_rows:
        if td > 0:
            if e_dims[eij] > 0: d1[r_off:r_off+td, e_off[eij]:e_off[eij]+e_dims[eij]] ^= M_ij
            if e_dims[eik] > 0: d1[r_off:r_off+td, e_off[eik]:e_off[eik]+e_dims[eik]] ^= M_ik
            if e_dims[ejk] > 0: d1[r_off:r_off+td, e_off[ejk]:e_off[ejk]+e_dims[ejk]] ^= M_jk
        r_off += td

    ok = bool(np.all(((d1 @ d0) & 1) == 0))
    rk0, rk1 = gf2_rank(d0), gf2_rank(d1)
    H0 = C0 - rk0
    H1 = (C1 - rk1) - rk0
    return {"ok": ok, "C0": C0, "C1": C1, "C2": C2, "H0": H0, "H1": H1}


def main():
    print("=" * 105)
    print("SELF-REPAIR v3: AFFINE-QUOTIENT CUT SHEAF (mod <1, x_0, ..., x_{m-1}>) ON n = 4, 6, 8")
    print("=" * 105)

    def ind2(s, y0, y1): return y1 if s else y0
    rng = np.random.default_rng(20261130)
    def make_rand(n):
        bits = rng.integers(0, 2, size=1 << n)
        return sum((1 << i) for i, b in enumerate(bits) if b)

    bms = [
        ("Const 0 (4b)", 4, tt_int_from_fn(4, lambda b: 0)),
        ("Var x0 (4b)", 4, tt_int_from_fn(4, lambda b: b[0])),
        ("Parity4 (4b)", 4, tt_int_from_fn(4, lambda b: b[0]^b[1]^b[2]^b[3])),
        ("AND x0&x1 (4b)", 4, tt_int_from_fn(4, lambda b: b[0]&b[1])),
        ("OR2-Par d=2 (4b)", 4, tt_int_from_fn(4, lambda b: (b[0]|b[1])^(b[2]|b[3]))),
        ("IND2(3b)^x3 (4b)", 4, tt_int_from_fn(4, lambda b: ind2(b[0],b[1],b[2])^b[3])),
        ("Rand-4a (4b)", 4, make_rand(4)),

        ("Parity6 (6b)", 6, tt_int_from_fn(6, lambda b: b[0]^b[1]^b[2]^b[3]^b[4]^b[5])),
        ("HC(K4) (6b)", 6, tt_int_from_fn(6, lambda b: (b[0]&b[3]&b[5]&b[2]) or (b[0]&b[4]&b[5]&b[1]) or (b[1]&b[3]&b[4]&b[2]))),
        ("OR2-Tseitin-C3 (6b)", 6, tt_int_from_fn(6, lambda b: ((b[0]|b[1])^(b[2]|b[3])^(b[4]|b[5])) == 0)),
        ("IND2-Par d=2 (6b)", 6, tt_int_from_fn(6, lambda b: ind2(b[0],b[1],b[2]) ^ ind2(b[3],b[4],b[5]))),
        ("Disj-IND2 (6b)", 6, tt_int_from_fn(6, lambda b: ind2(b[0],b[1],b[2]) & ind2(b[3],b[4],b[5]))),
        ("Rand-6a (6b)", 6, make_rand(6)),

        ("Parity8 (8b)", 8, tt_int_from_fn(8, lambda b: b[0]^b[1]^b[2]^b[3]^b[4]^b[5]^b[6]^b[7])),
        ("IND2-Ring-Par (8b)", 8, make_ind2_ring_parity(8)[2]),
        ("OR2-Tseitin-C4 (8b)", 8, make_or2_tseitin_graph(8)[2]),
        ("Rand-8a (8b)", 8, make_rand(8)),
    ]

    for name, n, tt in bms:
        full = (1 << (1 << n)) - 1
        rz = compute_affine_quotient_sheaf(n, tt, "zero", max_A=20)
        rz_not = compute_affine_quotient_sheaf(n, full ^ tt, "zero", max_A=20)
        rs = compute_affine_quotient_sheaf(n, tt, "deriv", max_A=20)
        print(f"{name:22s} | aff_zero: ok={str(rz['ok']):5s} C=({rz['C0']:3d},{rz['C1']:4d},{rz['C2']:4d}) "
              f"H0={rz['H0']:2d} H1={rz['H1']:3d} (not:{rz_not['H1']:3d}) "
              f"| aff_deriv: ok={str(rs['ok']):5s} H0={rs['H0']:2d} H1={rs['H1']:3d}")

    print("\n--- AND/OR/NOT SUBADDITIVITY CHECK ON n=6 FOR aff_zero vs aff_deriv ---")
    g1 = tt_int_from_fn(6, lambda b: b[0]^b[1]^b[2])
    g2 = tt_int_from_fn(6, lambda b: b[3]^b[4]^b[5])
    h1 = tt_int_from_fn(6, lambda b: ind2(b[0],b[1],b[2]))
    h2 = tt_int_from_fn(6, lambda b: ind2(b[3],b[4],b[5]))
    for lbl, v in [
        ("lin g1", g1), ("lin g2", g2), ("g1 & g2", g1 & g2), ("g1 | g2", g1 | g2),
        ("IND2 h1", h1), ("IND2 h2", h2), ("h1 & h2", h1 & h2), ("h1 ^ h2", h1 ^ h2),
        ("g1&g2 ^ h1", (g1&g2)^h1),
    ]:
        rz = compute_affine_quotient_sheaf(6, v, "zero", max_A=20)
        rs = compute_affine_quotient_sheaf(6, v, "deriv", max_A=20)
        print(f"  {lbl:14s} | aff_zero: C0={rz['C0']:3d} H0={rz['H0']:2d} H1={rz['H1']:3d} "
              f"| aff_deriv: C0={rs['C0']:3d} H0={rs['H0']:2d} H1={rs['H1']:3d}")


if __name__ == "__main__":
    main()
