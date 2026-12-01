#!/usr/bin/env python3
"""
STEP 1 SELF-REPAIR PROBE v2: Testing Upgraded Non-Linear, Mod-1, Symmetric-Fiber,
Polynomial-Quotient, and Aut(G)-Isotypic Cut-Poset Sheaves on n = 4, 6, 8.
"""

import itertools
import math
import os
import sys
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from deep_frontier_anti_cancellation_lab import tt_int_from_fn
from superlinear_cut_scaling import make_ind2_ring_parity, make_or2_tseitin_graph
from cut_poset_sheaf_probe import (
    gf2_rank, gf2_basis, gf2_linear_map_matrix, tt_to_vec, cofactor_matrix
)


def mod1_basis(mat: np.ndarray) -> np.ndarray:
    """
    Basis of span({1} union rows(mat)) QUOTIENTED by span({1})!
    Implemented canonically by appending constant vector 1 as pivot-0, reducing,
    OR equivalently: replace each row r with r ^ (r[0] * 1) so first entry is 0!
    Wait: since 1[0] == 1, the map v -> v ^ (v[0] * 1) projects F_2^D -> {w : w[0]=0} ≅ F_2^D / <1>!
    Check: for ¬f = 1 ^ f, (1 ^ r) ^ ((1 ^ r[0]) * 1) == r ^ (r[0] * 1)!
    SO NOT-INVARIANCE IS 100% EXACT!
    """
    if mat.size == 0:
        return np.zeros((0, mat.shape[1]), dtype=np.uint8)
    A = mat.copy() & 1
    A ^= A[:, :1]  # project modulo <1> canonically onto coordinate-0 == 0 hyperplane!
    return gf2_basis(A)


def restrict_mod1_pair(B_full: list, B_sub: list, fix_val: int):
    """Linear map on F_2^{B_full}/<1> -> F_2^{B_sub}/<1> by fixing extra bit(s) to fix_val in {0,1} and re-zeroing coord 0."""
    m_full = len(B_full)
    m_sub = len(B_sub)
    pos_in_sub = {var: m_sub - 1 - idx for idx, var in enumerate(B_sub)}
    map_idx = np.zeros(1 << m_full, dtype=np.int32)
    extra_match = np.ones(1 << m_full, dtype=bool)
    for idx, var in enumerate(B_full):
        bit_pos_full = m_full - 1 - idx
        bits = (np.arange(1 << m_full) >> bit_pos_full) & 1
        if var in pos_in_sub:
            map_idx |= bits << pos_in_sub[var]
        else:
            extra_match &= (bits == fix_val)

    def apply(vec: np.ndarray) -> np.ndarray:
        out = np.zeros(1 << m_sub, dtype=np.uint8)
        out[map_idx[extra_match]] = vec[extra_match]
        out ^= out[0]  # project modulo <1>
        return out

    return apply


def anf_projection(B: list, vec: np.ndarray, max_deg: int = 2) -> np.ndarray:
    """
    Mobius transform of Boolean vector `vec` (length 2^|B|) over GF(2), truncated to degrees 1..max_deg!
    Note: skipping degree 0 (constant term) automatically makes it NOT-invariant!
    """
    m = len(B)
    a = vec.copy() & 1
    for i in range(m):
        step = 1 << i
        for base in range(0, 1 << m, step << 1):
            a[base + step: base + 2 * step] ^= a[base: base + step]
    # Keep masks with 1 <= popcount <= max_deg
    keep = [mask for mask in range(1, 1 << m) if 1 <= mask.bit_count() <= max_deg]
    if not keep:
        return np.zeros(0, dtype=np.uint8)
    return a[keep]


def compute_mod1_poset_sheaf(n: int, tt_int: int, sheaf_type: str = "mod1_zero", max_A: int = 20):
    """
    Test:
      - 'mod1_zero': F(A) = span{f|_u, 1}/<1>, restriction x_j = 0 (2-cell cochain complex!)
      - 'mod1_twist': Edge e=(A1, A2) checks compatibility under BOTH x=0 and x=1 differences
      - 'anf_deg2_quot': Ideal-quotient sheaf where stalk at A is span of deg<=2 ANF monomials mod deg 0,
                         or equivalently F(A) modulo ideal of deg >= 3!
    """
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

    if sheaf_type == "anf_deg2_quot":
        # Project cofactors to ANF degrees 1..2!
        def get_basis_and_coords(A):
            mat, B = cofactor_matrix(n, T, A)
            proj = np.stack([anf_projection(B, mat[r], max_deg=2) for r in range(mat.shape[0])], axis=0)
            return gf2_basis(proj), B
        # Wait: fixing extra bit x_j=0 in ANF means dropping monomials containing x_j!
        def map_anf(B_full, B_sub, fix_val=0):
            # Convert ANF deg<=2 back? Wait: degree <= 2 restricted to x_j=0 or 1 stays degree <= 2!
            keep_full = [m for m in range(1, 1 << len(B_full)) if 1 <= m.bit_count() <= 2]
            keep_sub = [m for m in range(1, 1 << len(B_sub)) if 1 <= m.bit_count() <= 2]
            sub_pos = {m: idx for idx, m in enumerate(keep_sub)}
            # map variable index in B_full to bit in B_sub
            b_sub_idx = {v: len(B_sub) - 1 - idx for idx, v in enumerate(B_sub)}
            # Find bit positions in B_full that belong to B_sub vs eliminated
            elim_mask = 0
            full_to_sub_bits = []
            for idx, v in enumerate(B_full):
                bf = len(B_full) - 1 - idx
                if v in b_sub_idx:
                    full_to_sub_bits.append((bf, b_sub_idx[v]))
                else:
                    elim_mask |= (1 << bf)

            def apply(vec):
                out = np.zeros(len(keep_sub), dtype=np.uint8)
                for f_idx, fm in enumerate(keep_full):
                    if not vec[f_idx]:
                        continue
                    has_elim = (fm & elim_mask) != 0
                    if fix_val == 0 and has_elim:
                        continue
                    # project remaining variables onto B_sub
                    sm = 0
                    for bf, bs in full_to_sub_bits:
                        if (fm >> bf) & 1:
                            sm |= (1 << bs)
                    if sm != 0:
                        out[sub_pos[sm]] ^= 1
                return out
            return apply

        v_bases, v_Bs = [], []
        for A in verts:
            b, B = get_basis_and_coords(A)
            v_bases.append(b); v_Bs.append(B)
    else:
        v_bases, v_Bs = [], []
        for A in verts:
            mat, B = cofactor_matrix(n, T, A)
            v_bases.append(mod1_basis(mat))
            v_Bs.append(B)

    v_dims = [b.shape[0] for b in v_bases]
    v_off = []
    cur = 0
    for d in v_dims:
        v_off.append(cur); cur += d
    C0 = cur

    e_bases, e_Bs, e_dims, e_off, d0_blocks = [], [], [], [], []
    cur_e = 0
    for (i, j, U) in edges:
        if sheaf_type == "anf_deg2_quot":
            matU, BU = cofactor_matrix(n, T, U)
            projU = np.stack([anf_projection(BU, matU[r], max_deg=2) for r in range(matU.shape[0])], axis=0)
            bU = gf2_basis(projU)
            Mi = gf2_linear_map_matrix(v_bases[i], bU, map_anf(v_Bs[i], BU, 0))
            Mj = gf2_linear_map_matrix(v_bases[j], bU, map_anf(v_Bs[j], BU, 0))
        elif sheaf_type == "mod1_zero":
            matU, BU = cofactor_matrix(n, T, U)
            bU = mod1_basis(matU)
            Mi = gf2_linear_map_matrix(v_bases[i], bU, restrict_mod1_pair(v_Bs[i], BU, 0))
            Mj = gf2_linear_map_matrix(v_bases[j], bU, restrict_mod1_pair(v_Bs[j], BU, 0))
        else:  # mod1_sym: sum of x=0 and x=1 (equiv to derivative mod <1>!)
            matU, BU = cofactor_matrix(n, T, U)
            bU = mod1_basis(matU)
            f0i = restrict_mod1_pair(v_Bs[i], BU, 0)
            f1i = restrict_mod1_pair(v_Bs[i], BU, 1)
            f0j = restrict_mod1_pair(v_Bs[j], BU, 0)
            f1j = restrict_mod1_pair(v_Bs[j], BU, 1)
            # Symmetric difference across 0 and 1!
            Mi = gf2_linear_map_matrix(v_bases[i], bU, lambda v, f0=f0i, f1=f1i: f0(v) ^ f1(v))
            Mj = gf2_linear_map_matrix(v_bases[j], bU, lambda v, f0=f0j, f1=f1j: f0(v) ^ f1(v))

        e_bases.append(bU); e_Bs.append(BU); e_dims.append(bU.shape[0])
        e_off.append(cur_e); cur_e += bU.shape[0]
        d0_blocks.append((i, j, Mi, Mj))

    C1 = cur_e
    d0 = np.zeros((C1, C0), dtype=np.uint8)
    for e_idx, (i, j, Mi, Mj) in enumerate(d0_blocks):
        ed = e_dims[e_idx]
        if ed > 0:
            if v_dims[i] > 0:
                d0[e_off[e_idx]:e_off[e_idx]+ed, v_off[i]:v_off[i]+v_dims[i]] ^= Mi
            if v_dims[j] > 0:
                d0[e_off[e_idx]:e_off[e_idx]+ed, v_off[j]:v_off[j]+v_dims[j]] ^= Mj

    t_dims, d1_rows = [], []
    for (i, j, k, eij, eik, ejk, W) in tris:
        if sheaf_type == "anf_deg2_quot":
            matW, BW = cofactor_matrix(n, T, W)
            projW = np.stack([anf_projection(BW, matW[r], max_deg=2) for r in range(matW.shape[0])], axis=0)
            bW = gf2_basis(projW)
            td = bW.shape[0]
            t_dims.append(td)
            if td > 0:
                M_ij = gf2_linear_map_matrix(e_bases[eij], bW, map_anf(e_Bs[eij], BW, 0))
                M_ik = gf2_linear_map_matrix(e_bases[eik], bW, map_anf(e_Bs[eik], BW, 0))
                M_jk = gf2_linear_map_matrix(e_bases[ejk], bW, map_anf(e_Bs[ejk], BW, 0))
                d1_rows.append((td, eij, eik, ejk, M_ij, M_ik, M_jk))
            else:
                d1_rows.append((0, eij, eik, ejk, None, None, None))
        else:
            matW, BW = cofactor_matrix(n, T, W)
            bW = mod1_basis(matW)
            td = bW.shape[0]
            t_dims.append(td)
            if td > 0:
                if sheaf_type == "mod1_zero":
                    M_ij = gf2_linear_map_matrix(e_bases[eij], bW, restrict_mod1_pair(e_Bs[eij], BW, 0))
                    M_ik = gf2_linear_map_matrix(e_bases[eik], bW, restrict_mod1_pair(e_Bs[eik], BW, 0))
                    M_jk = gf2_linear_map_matrix(e_bases[ejk], bW, restrict_mod1_pair(e_Bs[ejk], BW, 0))
                else:
                    def sym_m(BF, BT):
                        f0 = restrict_mod1_pair(BF, BT, 0)
                        f1 = restrict_mod1_pair(BF, BT, 1)
                        return lambda v, a=f0, b=f1: a(v) ^ b(v)
                    M_ij = gf2_linear_map_matrix(e_bases[eij], bW, sym_m(e_Bs[eij], BW))
                    M_ik = gf2_linear_map_matrix(e_bases[eik], bW, sym_m(e_Bs[eik], BW))
                    M_jk = gf2_linear_map_matrix(e_bases[ejk], bW, sym_m(e_Bs[ejk], BW))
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

    cochain_ok = bool(np.all(((d1 @ d0) & 1) == 0))
    rk0, rk1 = gf2_rank(d0), gf2_rank(d1)
    H0 = C0 - rk0
    H1 = (C1 - rk1) - rk0
    return {"ok": cochain_ok, "C0": C0, "C1": C1, "H0": H0, "H1": H1}


def main():
    print("=" * 105)
    print("SELF-REPAIR v2: MOD-1 AFFINE QUOTIENT, SYMMETRIC DERIVATIVE MOD-1, AND DEG<=2 ANF QUOTIENT SHEAVES")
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
        r_m0 = compute_mod1_poset_sheaf(n, tt, "mod1_zero", max_A=20)
        r_m0_not = compute_mod1_poset_sheaf(n, full ^ tt, "mod1_zero", max_A=20)
        r_sym = compute_mod1_poset_sheaf(n, tt, "mod1_sym", max_A=20)
        r_anf = compute_mod1_poset_sheaf(n, tt, "anf_deg2_quot", max_A=20)
        print(f"{name:22s} | m1_zero: H0={r_m0['H0']:2d} H1={r_m0['H1']:3d} (not:{r_m0_not['H1']:3d}) "
              f"| m1_sym: ok={str(r_sym['ok']):5s} H0={r_sym['H0']:2d} H1={r_sym['H1']:3d} "
              f"| anf<=2: ok={str(r_anf['ok']):5s} C0={r_anf['C0']:3d} H0={r_anf['H0']:2d} H1={r_anf['H1']:3d}")

    print("\n--- AND/OR/NOT SUBADDITIVITY CHECK ON n=6 FOR m1_zero vs anf<=2 ---")
    g1 = tt_int_from_fn(6, lambda b: b[0]^b[1]^b[2])
    g2 = tt_int_from_fn(6, lambda b: b[3]^b[4]^b[5])
    h1 = tt_int_from_fn(6, lambda b: ind2(b[0],b[1],b[2]))
    h2 = tt_int_from_fn(6, lambda b: ind2(b[3],b[4],b[5]))
    for lbl, v in [
        ("lin g1", g1), ("lin g2", g2), ("g1 & g2", g1 & g2), ("g1 | g2", g1 | g2),
        ("IND2 h1", h1), ("IND2 h2", h2), ("h1 & h2", h1 & h2), ("h1 ^ h2", h1 ^ h2),
        ("(g1&g2)|(h1&h2)", (g1&g2)|(h1&h2)),
    ]:
        rm = compute_mod1_poset_sheaf(6, v, "mod1_zero", max_A=20)
        ra = compute_mod1_poset_sheaf(6, v, "anf_deg2_quot", max_A=20)
        print(f"  {lbl:18s} | m1_zero: C0={rm['C0']:3d} H0={rm['H0']:2d} H1={rm['H1']:3d} "
              f"| anf<=2: C0={ra['C0']:3d} H0={ra['H0']:2d} H1={ra['H1']:3d}")


if __name__ == "__main__":
    main()
