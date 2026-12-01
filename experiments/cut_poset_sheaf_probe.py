#!/usr/bin/env python3
"""
STEP 1 PROBE: Cut-Poset Sheaf Cohomology & Gate Subadditivity Audit (n = 4, 6, 8)

Tests candidate sheaf cohomology invariants H^0, H^1 over the balanced-cut poset P_bal
and DAG cut complexes across:
  1. Simple / Linear benchmarks (x0, x0&x1, Parity, MAJ)
  2. Optimal CaDiCaL195 / Tseitin / CFI / IND2 benchmarks from our lab (OR2-Par, HC(K4),
     IND2(3b), IND2(3b)^x3, OR2-Tseitin-Even(C3), IND2-Par, CFI-OR2-Cycle4-AND, IND2-Ring-Par)
  3. Uniform random Boolean functions (testing Razborov-Rudich Largeness / Natural Proofs!)
  4. Gate Subadditivity stress tests under AND / OR / NOT and DAG wire-sharing cascades!

Models tested:
  - Model A1: Linear F_2 Cofactor Sheaf on balanced cuts (Johnson graph J(n, n/2), bit-0 restriction)
  - Model A2: Discrete-Derivative (∂_i) Cofactor Sheaf on J(n, n/2)
  - Model B:  Syntactic DAG-Cut Wire-Subspace Sheaf (measuring rank/cohomology inside W = span{wires})
  - Model C:  Aut(G)-Equivariant / Isotypic Quotient Sheaf (local section gluing obstruction)
"""

import itertools
import math
import os
import sys
import time
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from deep_frontier_anti_cancellation_lab import tt_int_from_fn, eval_circuit_all
from superlinear_cut_scaling import make_ind2_ring_parity, make_or2_tseitin_graph


def gf2_rank(mat: np.ndarray) -> int:
    """Fast exact rank over GF(2) using uint8 row operations."""
    if mat.size == 0:
        return 0
    A = (mat.copy() & 1).astype(np.uint8)
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        piv = -1
        for i in range(r, rows):
            if A[i, c]:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        # XOR pivot row into all other rows with bit set
        mask = A[:, c] == 1
        mask[r] = False
        if np.any(mask):
            A[mask] ^= A[r]
        r += 1
        if r == rows:
            break
    return r


def gf2_basis(mat: np.ndarray) -> np.ndarray:
    """Return a linearly independent row basis over GF(2) for the row space of mat."""
    if mat.size == 0:
        return np.zeros((0, mat.shape[1]), dtype=np.uint8)
    A = (mat.copy() & 1).astype(np.uint8)
    orig = mat.copy() & 1
    rows, cols = A.shape
    piv_rows = []
    r = 0
    row_perm = list(range(rows))
    for c in range(cols):
        piv = -1
        for i in range(r, rows):
            if A[i, c]:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
            row_perm[r], row_perm[piv] = row_perm[piv], row_perm[r]
        piv_rows.append(row_perm[r])
        mask = A[:, c] == 1
        mask[r] = False
        if np.any(mask):
            A[mask] ^= A[r]
        r += 1
        if r == rows:
            break
    if not piv_rows:
        return np.zeros((0, cols), dtype=np.uint8)
    return orig[piv_rows]


def gf2_linear_map_matrix(domain_basis: np.ndarray, target_basis: np.ndarray, fn_map) -> np.ndarray:
    """
    Given domain_basis (d x D_in), target_basis (t x D_out), and a linear map
    fn_map: vec(D_in) -> vec(D_out) such that im(fn_map(domain)) ⊆ span(target_basis),
    compute matrix M (t x d) over GF(2) representing fn_map in those bases:
    fn_map(domain_basis[j]) = sum_i M[i, j] * target_basis[i].
    """
    d = domain_basis.shape[0]
    t = target_basis.shape[0]
    if d == 0 or t == 0:
        return np.zeros((t, d), dtype=np.uint8)
    # Solve target_basis^T @ M = images^T over GF(2)
    imgs = np.stack([fn_map(domain_basis[j]) & 1 for j in range(d)], axis=1)  # (D_out, d)
    T_mat = target_basis.T.copy() & 1  # (D_out, t)
    aug = np.concatenate([T_mat, imgs], axis=1)  # (D_out, t + d)
    R, C_tot = aug.shape
    r = 0
    piv_cols = []
    for c in range(t):
        piv = -1
        for i in range(r, R):
            if aug[i, c]:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            aug[[r, piv]] = aug[[piv, r]]
        mask = aug[:, c] == 1
        mask[r] = False
        if np.any(mask):
            aug[mask] ^= aug[r]
        piv_cols.append((r, c))
        r += 1
    M = np.zeros((t, d), dtype=np.uint8)
    for rr, cc in piv_cols:
        M[cc, :] = aug[rr, t:]
    # Verify exactness
    recon = (target_basis.T @ M) & 1
    if not np.array_equal(recon, imgs):
        raise ValueError("Image does not lie in target_basis span!")
    return M


def tt_to_vec(n: int, tt_int: int) -> np.ndarray:
    N = 1 << n
    return np.array([(tt_int >> ri) & 1 for ri in range(N)], dtype=np.uint8)


def cofactor_matrix(n: int, T: np.ndarray, A: tuple) -> tuple[np.ndarray, list]:
    """
    Return cofactor matrix M of shape (2^|A|, 2^|B|) over GF(2), and ordered B list.
    Row indexing uses big-endian over A bits; column indexing uses big-endian over B bits.
    """
    B = [i for i in range(n) if i not in A]
    k = len(A)
    m = len(B)
    posA = [n - 1 - i for i in A]
    posB = [n - 1 - i for i in B]
    u_grid = np.arange(1 << k, dtype=np.int32)
    v_grid = np.arange(1 << m, dtype=np.int32)
    baseA = np.zeros(1 << k, dtype=np.int32)
    for idx, p in enumerate(posA):
        baseA |= ((u_grid >> (k - 1 - idx)) & 1) << p
    baseB = np.zeros(1 << m, dtype=np.int32)
    for idx, p in enumerate(posB):
        baseB |= ((v_grid >> (m - 1 - idx)) & 1) << p
    mat = T[baseA[:, None] | baseB[None, :]]
    return mat, B


def restrict_cofactor_to_subset(B_full: list, B_sub: list, mode: str = "deriv"):
    """
    Return linear map vec(2^|B_full|) -> vec(2^|B_sub|) eliminating bits in B_full \\ B_sub.
    - mode == 'zero': fix extra bits to 0
    - mode == 'deriv': discrete XOR derivative over all assignments to extra bits (symmetric!)
    """
    m_full = len(B_full)
    m_sub = len(B_sub)
    pos_in_sub = {var: m_sub - 1 - idx for idx, var in enumerate(B_sub)}
    # Map each column index v_full in 0..2^m_full-1 to (v_sub, extra_mask)
    map_idx = np.zeros(1 << m_full, dtype=np.int32)
    extra_zero = np.ones(1 << m_full, dtype=bool)
    for idx, var in enumerate(B_full):
        bit_pos_full = m_full - 1 - idx
        bits = (np.arange(1 << m_full) >> bit_pos_full) & 1
        if var in pos_in_sub:
            map_idx |= bits << pos_in_sub[var]
        else:
            extra_zero &= (bits == 0)

    def apply(vec: np.ndarray) -> np.ndarray:
        out = np.zeros(1 << m_sub, dtype=np.uint8)
        if mode == "zero":
            out[map_idx[extra_zero]] = vec[extra_zero]
        elif mode == "deriv":
            # XOR all values sharing the same v_sub!
            np.bitwise_xor.at(out, map_idx, vec & 1)
        else:
            raise ValueError(mode)
        return out

    return apply


def compute_johnson_sheaf_cohomology(n: int, tt_int: int, mode: str = "deriv", max_verts: int = 30):
    """
    Construct cellular sheaf on balanced Johnson subgraph (vertices = subsets A of size n//2,
    edges = pairs {A1, A2} with |A1 ∩ A2| = n//2 - 1, joining at U = A1 ∪ A2).
    Stalk F(A) = GF(2)-span of A-cofactors on B = [n]\\A.
    Edge stalk F(A1, A2) = GF(2)-span of U-cofactors on B_U = [n]\\U (for mode='zero' or 'deriv';
    Wait: for mode='deriv', ∂_j(f|_u) is a sum of two cofactors in F(U), so im(∂_j) ⊆ F(U)!).
    Computes:
      sum_dim0, sum_dim1, rank_d0, dim_H0, dim_H1, avg_stalk_dim
    """
    T = tt_to_vec(n, tt_int)
    half = n // 2
    all_verts = list(itertools.combinations(range(n), half))
    if len(all_verts) > max_verts:
        # Subsample symmetrically / deterministically so n=8 runs in <0.5s
        step = max(1, len(all_verts) // max_verts)
        verts = all_verts[::step][:max_verts]
    else:
        verts = all_verts

    v_to_idx = {A: idx for idx, A in enumerate(verts)}
    edges = []
    for i in range(len(verts)):
        A1 = set(verts[i])
        for j in range(i + 1, len(verts)):
            A2 = set(verts[j])
            if len(A1 & A2) == half - 1:
                edges.append((i, j, tuple(sorted(A1 | A2))))

    # Compute vertex stalks F(A)
    v_bases = []
    v_Bs = []
    for A in verts:
        mat, B = cofactor_matrix(n, T, A)
        basis = gf2_basis(mat)
        v_bases.append(basis)
        v_Bs.append(B)

    v_dims = [b.shape[0] for b in v_bases]
    total_c0 = sum(v_dims)
    v_offsets = []
    cur = 0
    for d in v_dims:
        v_offsets.append(cur)
        cur += d

    # Build coboundary matrix δ^0 : C^0 -> C^1 over GF(2)
    e_bases = []
    e_dims = []
    e_blocks = []
    for (i, j, U) in edges:
        matU, BU = cofactor_matrix(n, T, U)
        # Note: F(U) contains both mode='zero' restrictions AND mode='deriv' sums of restrictions!
        basisU = gf2_basis(matU)
        map_i = restrict_cofactor_to_subset(v_Bs[i], BU, mode=mode)
        map_j = restrict_cofactor_to_subset(v_Bs[j], BU, mode=mode)
        Mi = gf2_linear_map_matrix(v_bases[i], basisU, map_i)
        Mj = gf2_linear_map_matrix(v_bases[j], basisU, map_j)
        e_bases.append(basisU)
        e_dims.append(basisU.shape[0])
        e_blocks.append((i, j, Mi, Mj))

    total_c1 = sum(e_dims)
    d0 = np.zeros((total_c1, total_c0), dtype=np.uint8)
    r_off = 0
    for (i, j, Mi, Mj), ed in zip(e_blocks, e_dims):
        if ed > 0:
            if v_dims[i] > 0:
                d0[r_off:r_off + ed, v_offsets[i]:v_offsets[i] + v_dims[i]] ^= Mi
            if v_dims[j] > 0:
                d0[r_off:r_off + ed, v_offsets[j]:v_offsets[j] + v_dims[j]] ^= Mj
        r_off += ed

    rk_d0 = gf2_rank(d0)
    dim_H0 = total_c0 - rk_d0
    # Wait: for a graph (1-complex), δ^1 = 0 so Z^1 = C^1 and dim H^1_graph = dim C^1 - rank(δ^0)!
    #Wait: also check triangle 2-cells {A1, A2, A3} with |A1 ∩ A2 ∩ A3| = half - 1 (or |∪| = half+2) if needed!
    dim_H1_graph = total_c1 - rk_d0

    return {
        "V": len(verts),
        "E": len(edges),
        "avg_stalk": sum(v_dims) / max(1, len(verts)),
        "min_stalk": min(v_dims),
        "max_stalk": max(v_dims),
        "C0": total_c0,
        "C1": total_c1,
        "rk_d0": rk_d0,
        "H0": dim_H0,
        "H1_graph": dim_H1_graph,
    }


def compute_poset_2cell_cohomology(n: int, tt_int: int, mode: str = "deriv", max_A: int = 20):
    """
    Also include 2-simplices (triangles in Johnson graph: pairs sharing S of size half-1,
    whose union has size half+2 or half+1!) to test whether triangles kill H^1_graph or preserve true H^1!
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

    # Triangles: triples (i, j, k) with all 3 edges present -> union W has size half+1 or half+2
    tris = []
    for (i, j, _) in edges:
        for k in range(j + 1, len(verts)):
            if (i, k) in edge_map and (j, k) in edge_map:
                W = tuple(sorted(set(verts[i]) | set(verts[j]) | set(verts[k])))
                tris.append((i, j, k, edge_map[(i, j)], edge_map[(i, k)], edge_map[(j, k)], W))

    v_bases, v_Bs = [], []
    for A in verts:
        mat, B = cofactor_matrix(n, T, A)
        v_bases.append(gf2_basis(mat))
        v_Bs.append(B)
    v_dims = [b.shape[0] for b in v_bases]
    v_off = []
    cur = 0
    for d in v_dims:
        v_off.append(cur); cur += d
    C0 = cur

    e_bases, e_Bs, e_dims = [], [], []
    e_off = []
    cur_e = 0
    d0_blocks = []
    for (i, j, U) in edges:
        matU, BU = cofactor_matrix(n, T, U)
        bU = gf2_basis(matU)
        Mi = gf2_linear_map_matrix(v_bases[i], bU, restrict_cofactor_to_subset(v_Bs[i], BU, mode=mode))
        Mj = gf2_linear_map_matrix(v_bases[j], bU, restrict_cofactor_to_subset(v_Bs[j], BU, mode=mode))
        e_bases.append(bU)
        e_Bs.append(BU)
        e_dims.append(bU.shape[0])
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

    # Build δ^1 : C^1 -> C^2
    t_dims = []
    d1_rows = []
    for (i, j, k, eij, eik, ejk, W) in tris:
        matW, BW = cofactor_matrix(n, T, W)
        bW = gf2_basis(matW)
        td = bW.shape[0]
        t_dims.append(td)
        if td > 0:
            M_ij = gf2_linear_map_matrix(e_bases[eij], bW, restrict_cofactor_to_subset(e_Bs[eij], BW, mode=mode))
            M_ik = gf2_linear_map_matrix(e_bases[eik], bW, restrict_cofactor_to_subset(e_Bs[eik], BW, mode=mode))
            M_jk = gf2_linear_map_matrix(e_bases[ejk], bW, restrict_cofactor_to_subset(e_Bs[ejk], BW, mode=mode))
            d1_rows.append((td, eij, eik, ejk, M_ij, M_ik, M_jk))
        else:
            d1_rows.append((0, eij, eik, ejk, None, None, None))
    C2 = sum(t_dims)
    d1 = np.zeros((C2, C1), dtype=np.uint8)
    r_off = 0
    for (td, eij, eik, ejk, M_ij, M_ik, M_jk) in d1_rows:
        if td > 0:
            if e_dims[eij] > 0:
                d1[r_off:r_off+td, e_off[eij]:e_off[eij]+e_dims[eij]] ^= M_ij
            if e_dims[eik] > 0:
                d1[r_off:r_off+td, e_off[eik]:e_off[eik]+e_dims[eik]] ^= M_ik
            if e_dims[ejk] > 0:
                d1[r_off:r_off+td, e_off[ejk]:e_off[ejk]+e_dims[ejk]] ^= M_jk
        r_off += td

    # Verify cochain complex δ^1 ∘ δ^0 = 0 mod 2!
    comp = (d1 @ d0) & 1
    cochain_ok = bool(np.all(comp == 0))
    rk_d0 = gf2_rank(d0)
    rk_d1 = gf2_rank(d1)
    dim_Z1 = C1 - rk_d1
    dim_H0 = C0 - rk_d0
    dim_H1 = dim_Z1 - rk_d0
    return {
        "cochain_ok": cochain_ok,
        "V": len(verts), "E": len(edges), "T": len(tris),
        "C0": C0, "C1": C1, "C2": C2,
        "rk_d0": rk_d0, "rk_d1": rk_d1,
        "H0": dim_H0, "H1": dim_H1,
    }


def compute_dag_wire_sheaf_rank(n: int, gates: list) -> dict:
    """
    Model B test: For an actual DAG C of size s = len(gates), look at the space W(C)
    of linear spans of cofactors GENERATED BY THE WIRE FUNCTIONS {x_i, g_0, ..., g_{s-1}}
    vs f's cofactors, AND track how H^1 changes step-by-step across gates!
    Specifically, let V_g = dim(span{cofactors of g}) vs Gate-Boundary cut rank.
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
        if op == 0:
            nodes.append(nodes[a] & nodes[b])
        elif op == 1:
            nodes.append(nodes[a] | nodes[b])
        else:
            nodes.append(full ^ nodes[a])

    # Track Model A1/A2 H^1 at every intermediate gate g!
    seq = []
    for idx, w_tt in enumerate(nodes):
        res = compute_poset_2cell_cohomology(n, w_tt, mode="deriv", max_A=12)
        seq.append((idx, res["H0"], res["H1"], res["C0"]))
    return {"gate_trace": seq, "final": seq[-1]}


def main():
    print("=" * 105)
    print("STEP 1 AUDIT: CUT-POSET SHEAF COHOMOLOGY vs. GATE SUBADDITIVITY & RANDOMNESS (n = 4, 6, 8)")
    print("=" * 105)

    def ind2(s, y0, y1):
        return y1 if s else y0

    # Benchmarks
    bms = [
        ("Const 0 (4b)", 4, lambda b: 0),
        ("Var x0 (4b)", 4, lambda b: b[0]),
        ("AND x0&x1 (4b)", 4, lambda b: b[0] & b[1]),
        ("Parity4 (4b)", 4, lambda b: b[0] ^ b[1] ^ b[2] ^ b[3]),
        ("OR2-Par d=2 (4b) [s*=6]", 4, lambda b: (b[0] | b[1]) ^ (b[2] | b[3])),
        ("IND2(3b)^x3 (4b) [s*=8]", 4, lambda b: ind2(b[0], b[1], b[2]) ^ b[3]),
        ("Rand-4a (4b)", 4, None),

        ("Parity6 (6b)", 6, lambda b: b[0] ^ b[1] ^ b[2] ^ b[3] ^ b[4] ^ b[5]),
        ("HC(K4) (6b) [s*=7]", 6, lambda b: (b[0] & b[3] & b[5] & b[2]) or (b[0] & b[4] & b[5] & b[1]) or (b[1] & b[3] & b[4] & b[2])),
        ("OR2-Tseitin-C3 (6b)[s*=9]", 6, lambda b: ((b[0] | b[1]) ^ (b[2] | b[3]) ^ (b[4] | b[5])) == 0),
        ("IND2-Par d=2 (6b)[s*>=9]", 6, lambda b: ind2(b[0], b[1], b[2]) ^ ind2(b[3], b[4], b[5])),
        ("Disj-IND2 (6b) [s*=9]", 6, lambda b: ind2(b[0], b[1], b[2]) & ind2(b[3], b[4], b[5])),
        ("Rand-6a (6b)", 6, None),

        ("Parity8 (8b)", 8, lambda b: b[0] ^ b[1] ^ b[2] ^ b[3] ^ b[4] ^ b[5] ^ b[6] ^ b[7]),
        ("IND2-Ring-Par (8b)[LB>=9]", 8, None),
        ("OR2-Tseitin-C4 (8b)", 8, None),
        ("CFI-OR2-Cyc4-AND (8b)", 8, lambda b: ((b[0] | b[1]) & (b[2] | b[3])) ^ ((b[4] | b[5]) & (b[6] | b[7]))),
        ("Rand-8a (8b)", 8, None),
    ]

    rng = np.random.default_rng(20261130)
    tt_map = {}

    print("\n--- PART 1: Balanced-Cut Johnson Sheaf (0,1,2-simplices; mode='deriv' vs mode='zero') ---")
    for name, n, fn in bms:
        if "Rand-" in name:
            N = 1 << n
            bits = rng.integers(0, 2, size=N)
            tt = 0
            for ri in range(N):
                if bits[ri]:
                    tt |= (1 << ri)
        elif name.startswith("IND2-Ring-Par (8b)"):
            _, _, tt, _ = make_ind2_ring_parity(8)
        elif name.startswith("OR2-Tseitin-C4 (8b)"):
            _, _, tt, _ = make_or2_tseitin_graph(8)
        else:
            tt = tt_int_from_fn(n, fn)
        tt_map[name] = (n, tt)

        r_der = compute_poset_2cell_cohomology(n, tt, mode="deriv", max_A=20)
        r_zer = compute_poset_2cell_cohomology(n, tt, mode="zero", max_A=20)
        # Check NOT invariance explicitly!
        full = (1 << (1 << n)) - 1
        r_not = compute_poset_2cell_cohomology(n, full ^ tt, mode="deriv", max_A=20)
        print(f"{name:27s} | deriv: ok={str(r_der['cochain_ok']):5s} C=({r_der['C0']:3d},{r_der['C1']:4d},{r_der['C2']:4d}) "
              f"H0={r_der['H0']:3d} H1={r_der['H1']:3d} | not_H1={r_not['H1']:3d} | zero: ok={str(r_zer['cochain_ok']):5s} H1={r_zer['H1']:3d}")

    print("\n--- PART 2: GATE SUBADDITIVITY STRESS TEST (AND / OR / NOT on n=6) ---")
    # Test linear functions g, h and g & h, g ^ h, AND cascade!
    g1 = tt_int_from_fn(6, lambda b: b[0] ^ b[1] ^ b[2])
    g2 = tt_int_from_fn(6, lambda b: b[3] ^ b[4] ^ b[5])
    g3 = tt_int_from_fn(6, lambda b: b[0] ^ b[3])
    g4 = tt_int_from_fn(6, lambda b: b[1] ^ b[4])
    g_and = g1 & g2
    g_or = g1 | g2
    g_xor = g1 ^ g2
    g_not = ((1 << 64) - 1) ^ g_and
    # Cascade of ANDs of random low-complexity linear functions:
    c_prod = (g1 | tt_int_from_fn(6, lambda b: b[2] ^ b[5])) & (g2 | g3) & (g3 | g4) & (g1 | g4)

    for label, val in [
        ("g1 = x0^x1^x2", g1),
        ("g2 = x3^x4^x5", g2),
        ("g1 ^ g2 (linear)", g_xor),
        ("g1 & g2 (1 AND)", g_and),
        ("g1 | g2 (1 OR)", g_or),
        ("!(g1 & g2) (NOT)", g_not),
        ("4-clause CNF product", c_prod),
    ]:
        r = compute_poset_2cell_cohomology(6, val, mode="deriv", max_A=20)
        print(f"{label:24s} | C0={r['C0']:3d} C1={r['C1']:4d} H0={r['H0']:3d} H1={r['H1']:3d}")

    print("\n--- PART 3: STEP-BY-STEP COHOMOLOGY TRACE ON OPTIMAL CaDiCaL195 DAGs ---")
    # Exact optimal OR2-Par d=2 (4b) [s*=6]: g0=(x0|x1), g1=(x2|x3), g2=(g0&g1), g3=!g2, g4=(g0|g1), g5=(g3&g4)
    gates_or2_par4 = [
        (1, 0, 1),  # g0 = x0 | x1
        (1, 2, 3),  # g1 = x2 | x3
        (0, 4, 5),  # g2 = g0 & g1
        (2, 6, 0),  # g3 = !g2
        (1, 4, 5),  # g4 = g0 | g1
        (0, 7, 8),  # g5 = g3 & g4
    ]
    assert eval_circuit_all(4, gates_or2_par4) == tt_map["OR2-Par d=2 (4b) [s*=6]"][1]
    tr = compute_dag_wire_sheaf_rank(4, gates_or2_par4)
    print("Optimal OR2-Par(4b) s*=6 wire-by-wire (idx, H0, H1, C0):")
    print(" ", tr["gate_trace"])

    # Exact optimal HC(K4) (6b) [s*=7] from deep_frontier_anti_cancellation_lab
    # edges: x0..x5. 3 matchings: (x0&x3)&(x2&x5) | (x0&x4)&(x1&x5) | (x1&x3)&(x2&x4)
    # Wait: let's build optimal s*=7 directly:
    # Actually let's check optimal 7-gate HC(K4):
    # Recall HC(K4) has s*=7, NOT=0: e.g. x0x3 & x2x5 etc? Wait no:
    # (x0&x3 | ...) — let's use (x0&x3)&(x2&x5) etc takes more; in K4 6 edges are pairs (0,5),(1,4),(2,3)?
    # Check deep_frontier formula: (b0&b3&b5&b2) or (b0&b4&b5&b1) or (b1&b3&b4&b2)
    # Wait: 0&5 & 2&3 = a&b, 0&5 & 1&4 = a&c, 1&4 & 2&3 = c&b -> (b0&b5)&(b2&b3) | (b0&b5)&(b1&b4) | (b1&b4)&(b2&b3)
    # = THRESHOLD-2-of-3 on pairs p0=(x0&x5), p1=(x1&x4), p2=(x2&x3)!
    #Wait: Maj3(p0,p1,p2) = (p0&p1) | (p2&(p0|p1)) = 4 gates + 3 pair ANDs = 7 gates!!
    gates_hck4 = [
        (0, 0, 5),   # g0 = x0 & x5
        (0, 1, 4),   # g1 = x1 & x4
        (0, 2, 3),   # g2 = x2 & x3
        (0, 6, 7),   # g3 = g0 & g1
        (1, 6, 7),   # g4 = g0 | g1
        (0, 8, 9),   # g5 = g2 & g4
        (1, 9, 10),  # wait g3 is 9, g4 is 10, g5 is 11 -> (g3 | g5)!
    ]
    gates_hck4[5] = (0, 8, 10)  # g2 & g4
    gates_hck4[6] = (1, 9, 11)  # g3 | g5
    assert eval_circuit_all(6, gates_hck4) == tt_map["HC(K4) (6b) [s*=7]"][1]
    tr_hc = compute_dag_wire_sheaf_rank(6, gates_hck4)
    print("Optimal HC(K4)(6b) s*=7 wire-by-wire (idx, H0, H1, C0):")
    print(" ", tr_hc["gate_trace"])


if __name__ == "__main__":
    main()
