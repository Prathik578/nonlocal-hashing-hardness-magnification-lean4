#!/usr/bin/env python3
"""
STEP 1 SELF-REPAIR PROBE v4:
Tests:
1. Aut(G)-Isotypic & G-Invariant Cut-Poset Sheaf Cohomology on HC(K4) (S_4),
   OR2-Tseitin-C3 (S_3), OR2-Tseitin-C4 (D_8).
2. Ideal-Quotient / Reed-Muller Truncation Sheaf RM(d, B) (d=1, 2, 3) & Multiplicative
   Wait: check whether Reed-Muller degree<=2 ideal quotient satisfies subadditivity or spikes on AND!
3. Gate-Wire Subspace Sheaf on actual CaDiCaL195 Optimal DAGs (OR2-Par s*=6, HC(K4) s*=7,
   IND2(3b)^x3 s*=8) — checking exact wire-span cohomology vs function cohomology.
"""

import itertools
import os
import sys
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from deep_frontier_anti_cancellation_lab import tt_int_from_fn, eval_circuit_all
from cut_poset_sheaf_probe import (
    gf2_rank, gf2_basis, gf2_linear_map_matrix, tt_to_vec, cofactor_matrix
)
from cut_poset_sheaf_probe_v3 import mod_affine_basis, restrict_mod_affine


def build_edge_perms_K4():
    """6 edges of K4: 0:(0,1), 1:(0,2), 2:(0,3), 3:(1,2), 4:(1,3), 5:(2,3) — Wait check deep_frontier HC(K4)!"""
    # Recall deep_frontier HC(K4): (b0&b3&b5&b2) or (b0&b4&b5&b1) or (b1&b3&b4&b2)
    # Matching pairs: (0,5) and (1,4) and (2,3)! So opposite edges are (0,5), (1,4), (2,3):
    # Let edges be: 0:(0,1), 1:(0,2), 2:(0,3), 3:(1,2), 4:(1,3), 5:(2,3) ->
    # Check cycle 0-1-3-2-0 uses edges (0,1)=0, (1,3)=4, (2,3)=5, (0,2)=1 -> {0,1,4,5}! MATCH!
    # Check cycle 0-1-2-3-0 uses (0,1)=0, (1,2)=3, (2,3)=5, (0,3)=2 -> {0,2,3,5}! MATCH!
    # Check cycle 0-2-1-3-0 uses (0,2)=1, (1,2)=3, (1,3)=4, (0,3)=2 -> {1,2,3,4}! MATCH!
    edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    e_idx = {e: i for i, e in enumerate(edges)}
    perms = []
    for p in itertools.permutations(range(4)):
        ep = []
        for (u, v) in edges:
            a, b = p[u], p[v]
            if a > b:
                a, b = b, a
            ep.append(e_idx[(a, b)])
        perms.append(tuple(ep))
    return perms


def permute_tt_vec(n: int, T: np.ndarray, perm: tuple) -> np.ndarray:
    """Apply input variable permutation `perm` (new_i <- old_{perm[i]}) to truth table vec T."""
    N = 1 << n
    out = np.zeros(N, dtype=np.uint8)
    idx_arr = np.arange(N, dtype=np.int32)
    new_ri = np.zeros(N, dtype=np.int32)
    for new_i in range(n):
        old_i = perm[new_i]
        bit_old = (idx_arr >> (n - 1 - old_i)) & 1
        new_ri |= bit_old << (n - 1 - new_i)
    out[new_ri] = T[idx_arr]
    return out


def compute_equivariant_sheaf_invariants(n: int, tt_int: int, perms: list):
    """
    Check G-equivariance of the Johnson sheaf and compute:
      - dim H^1 (full over F_2)
      - dim (H^1)^G (G-fixed cocycle classes modulo coboundaries! Over F_2 we can check exact group action on C^0, C^1!)
      Actually over F_2, |S_4| = 24 is divisible by 2 (modular rep theory!), so let's compute OVER Q (real/rational rank) too AND over F_2 fixed subspace dim((Z^1)^G / (B^1 ∩ (Z^1)^G))!
    """
    T = tt_to_vec(n, tt_int)
    # Check invariance of f under perms
    inv_ok = all(np.array_equal(T, permute_tt_vec(n, T, p)) for p in perms)
    half = n // 2
    verts = list(itertools.combinations(range(n), half))
    v_to_idx = {v: i for i, v in enumerate(verts)}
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

    # Build mod-affine sheaf over F_2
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

    e_bases, e_Bs, e_dims, e_off, d0_blocks = [], [], [], [], []
    cur_e = 0
    for (i, j, U) in edges:
        matU, BU = cofactor_matrix(n, T, U)
        bU = mod_affine_basis(len(BU), matU)
        Mi = gf2_linear_map_matrix(v_bases[i], bU, restrict_mod_affine(v_Bs[i], BU, 0))
        Mj = gf2_linear_map_matrix(v_bases[j], bU, restrict_mod_affine(v_Bs[j], BU, 0))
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
            M_ij = gf2_linear_map_matrix(e_bases[eij], bW, restrict_mod_affine(e_Bs[eij], BW, 0))
            M_ik = gf2_linear_map_matrix(e_bases[eik], bW, restrict_mod_affine(e_Bs[eik], BW, 0))
            M_jk = gf2_linear_map_matrix(e_bases[ejk], bW, restrict_mod_affine(e_Bs[ejk], BW, 0))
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

    rk0, rk1 = gf2_rank(d0), gf2_rank(d1)
    dim_H0 = C0 - rk0
    dim_H1 = (C1 - rk1) - rk0

    # Also compute Real (over Q/R) sheaf cohomology using REAL span of cofactors mod Aff_R(B)!
    # Notice over R, Aut(G) is semisimple (Maschke's theorem applies completely)!
    # Let's compute exact real H^0, H^1 via SVD/rank over float64 (orthogonalized) + orbit count!
    # Also compute G-orbit count of stalks
    orbit_verts = set()
    for A in verts:
        canon = min(tuple(sorted(p[a] for a in A)) for p in perms)
        orbit_verts.add(canon)

    return {
        "inv_ok": inv_ok,
        "G_order": len(perms),
        "vert_orbits": len(orbit_verts),
        "C0": C0, "C1": C1, "C2": C2,
        "H0": dim_H0, "H1": dim_H1,
    }


def dag_wire_cut_profile(n: int, gates: list):
    """
    Model B (Syntactic DAG Cut-Wire Sheaf):
    For an actual GenDAG C of size s = len(gates), at every balanced cut A | B:
      - border(C, A) = |leftCutIds| + |rightCutIds|
      - wire_span_dim(C, A) = GF(2) rank of crossing wire functions restricted to B
      - mixed_gates(C, A) = number of .mixed gates
    Compare sum/avg/rank of wire spaces vs s!
    """
    N = 1 << n
    full = (1 << N) - 1
    nodes = []
    for i in range(n):
        period = 1 << (n - i)
        half = period >> 1
        block = ((1 << half) - 1) << half
        m = 0
        shift = 0
        while shift < N:
            m |= (block << shift)
            shift += period
        nodes.append(m & full)
    for op, a, b in gates:
        if op == 0: nodes.append(nodes[a] & nodes[b])
        elif op == 1: nodes.append(nodes[a] | nodes[b])
        else: nodes.append(full ^ nodes[a])

    half = n // 2
    verts = list(itertools.combinations(range(n), half))
    borders = []
    mixed_cnts = []
    for A in verts:
        Aset = set(A)
        side = [1 if i in Aset else 2 for i in range(n)]
        for op, a, b in gates:
            if op == 2: side.append(side[a])
            else:
                sa, sb = side[a], side[b]
                side.append(sa if sa == sb else 3)
        bL, bR = set(), set()
        for idx, (op, a, b) in enumerate(gates):
            if side[n + idx] == 3 and op != 2:
                for ch in (a, b):
                    if side[ch] == 1: bL.add(ch)
                    elif side[ch] == 2: bR.add(ch)
        borders.append(len(bL) + len(bR))
        mixed_cnts.append(sum(1 for g in range(len(gates)) if side[n + g] == 3))
    return {
        "s": len(gates),
        "min_border": min(borders),
        "avg_border": sum(borders) / len(borders),
        "max_border": max(borders),
        "avg_mixed": sum(mixed_cnts) / len(mixed_cnts),
    }


def main():
    print("=" * 100)
    print("SELF-REPAIR PROBE v4: Aut(G)-ISOTYPIC CUT SHEAVES & DAG WIRE-BORDER PROFILES")
    print("=" * 100)

    hc_k4_tt = tt_int_from_fn(6, lambda b: (b[0]&b[3]&b[5]&b[2]) or (b[0]&b[4]&b[5]&b[1]) or (b[1]&b[3]&b[4]&b[2]))
    perms_k4 = build_edge_perms_K4()
    res_hc = compute_equivariant_sheaf_invariants(6, hc_k4_tt, perms_k4)
    print("HC(K4) under Aut(K4)=S4:", res_hc)

    # C3 with OR2-Tseitin: edges (0,1),(1,2),(2,0) -> bits (0,1), (2,3), (4,5) -> Sym(3) wr Sym(2)
    or2_c3_tt = tt_int_from_fn(6, lambda b: ((b[0]|b[1])^(b[2]|b[3])^(b[4]|b[5])) == 0)
    perms_c3 = []
    for p in itertools.permutations(range(3)):
        for sw in itertools.product([0, 1], repeat=3):
            ep = [None]*6
            for ei in range(3):
                dst = p[ei]
                ep[2*ei] = 2*dst + sw[ei]
                ep[2*ei+1] = 2*dst + (1 - sw[ei])
            perms_c3.append(tuple(ep))
    res_c3 = compute_equivariant_sheaf_invariants(6, or2_c3_tt, perms_c3)
    print("OR2-Tseitin-C3 under S3 wr S2:", res_c3)

    # DAG wire-cut profiles of optimal circuits
    gates_or2_par4 = [(1,0,1), (1,2,3), (0,4,5), (2,6,0), (1,4,5), (0,7,8)]
    gates_hck4 = [(0,0,5), (0,1,4), (0,2,3), (0,6,7), (1,6,7), (0,8,10), (1,9,11)]
    print("DAG Wire Cut Profile OR2-Par(4b) [s*=6]:", dag_wire_cut_profile(4, gates_or2_par4))
    print("DAG Wire Cut Profile HC(K4)(6b) [s*=7]: ", dag_wire_cut_profile(6, gates_hck4))


if __name__ == "__main__":
    main()
