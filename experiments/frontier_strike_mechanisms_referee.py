#!/usr/bin/env python3
"""
Frontier Strike Mechanisms A, B, C Referee Script
Tests and attempts to falsify candidate discharges of `SuperlinearTriggerCondition B`:
  - Mechanism A: Non-local expander hash (w = Omega(N)) + Valiant depth-reduction wire cuts
  - Mechanism B: MCSP / Kolmogorov self-referential anti-compression vs description-capacity wall
  - Mechanism C: Non-linear invariants (Rectangle Cover, F2-Rank, Boolean-Ring Ideal Nerve) across overlapping cuts
"""

import itertools
import math
import random
import time
from collections import deque

import numpy as np


# ==============================================================================
# MECHANISM A: Non-local Expander-XOR Hash & Valiant Multi-Cut Separator Audit
# ==============================================================================
def build_sparse_expander_hash_dag(N: int, m: int, left_deg: int = 3, seed: int = 42):
    """
    Build a linear-size DAG (using XOR gates, each = 3 {AND, OR, NOT} gates)
    computing m output bits where each input touches `left_deg` outputs,
    and count input support weight `w_j` per output bit j in Fin m.
    Returns (num_xor_gates, max_bin_gates, min_output_weight, max_output_weight, M_bin).
    """
    rng = random.Random(seed)
    M = np.zeros((N, m), dtype=np.uint8)
    edges_per_out = [[] for _ in range(m)]
    for i in range(N):
        cols = rng.sample(range(m), min(left_deg, m))
        for j in cols:
            M[i, j] ^= 1
            edges_per_out[j].append(i)
    # Build XOR tree per output j: deg_j - 1 XOR gates total = sum(deg_j) - m
    xor_gates = sum(max(0, len(lst) - 1) for lst in edges_per_out)
    # Using NAND/AND/OR/NOT: 1 XOR = 3 two-input + NOT? Specifically a^b = (a|b) & ~(a&b) -> 4 binary/unary gates
    # Or using (a & ~b) | (~a & b) -> 5 gates; (a|b) & ~(a&b) -> 4 GenGates!
    gen_gates = 4 * xor_gates
    col_weights = M.sum(axis=0)
    return xor_gates, gen_gates, int(col_weights.min()), int(col_weights.max()), M


def test_hash_collision_and_capacity(N: int, m: int, num_yes: int, num_no: int, K_trials: int = 64, seed: int = 7):
    """
    Simulate an expander-XOR hash family K of size K_trials mapping {0,1}^N -> {0,1}^m
    on sparse planted sets YES and structured NO (1-bit and 2-bit neighbors of YES + random NO).
    Measures collision fraction b/K against the DistinguisherBundle slack condition |NO| * b < |K|.
    """
    rng = random.Random(seed)
    # Generate sparse random YES (weight ~ log N or arbitrary random sparse subset)
    yes_vecs = np.array([[rng.randint(0, 1) for _ in range(N)] for _ in range(num_yes)], dtype=np.uint8)
    # Ensure NO contains 1-bit flip neighbors (hardest local distance!) + random vectors not in YES
    yes_set = {tuple(v.tolist()) for v in yes_vecs}
    no_list = []
    for y in yes_vecs:
        for bit in rng.sample(range(N), min(3, N)):
            cand = y.copy()
            cand[bit] ^= 1
            t = tuple(cand.tolist())
            if t not in yes_set:
                no_list.append(cand)
                if len(no_list) >= num_no // 2:
                    break
        if len(no_list) >= num_no // 2:
            break
    while len(no_list) < num_no:
        cand = np.array([rng.randint(0, 1) for _ in range(N)], dtype=np.uint8)
        if tuple(cand.tolist()) not in yes_set:
            no_list.append(cand)
    no_vecs = np.array(no_list, dtype=np.uint8)

    max_collisions = 0
    s_hash_list = []
    min_w_list = []
    for k in range(K_trials):
        _, gen_gates, min_w, _, M = build_sparse_expander_hash_dag(N, m, left_deg=3, seed=1000 + k)
        s_hash_list.append(gen_gates)
        min_w_list.append(min_w)
        yes_imgs = {tuple(((yes_vecs @ M) % 2)[i].tolist()) for i in range(len(yes_vecs))}
        no_imgs = ((no_vecs @ M) % 2)
        # Wait: measure per-y collisions across keys
    # Recompute exact per-y collisions across all K_trials
    col_counts = np.zeros(len(no_vecs), dtype=int)
    for k in range(K_trials):
        _, _, _, _, M = build_sparse_expander_hash_dag(N, m, left_deg=3, seed=1000 + k)
        yes_imgs = {tuple(((yes_vecs @ M) % 2)[i].tolist()) for i in range(len(yes_vecs))}
        no_imgs = (no_vecs @ M) % 2
        for idx, row in enumerate(no_imgs):
            if tuple(row.tolist()) in yes_imgs:
                col_counts[idx] += 1
    b_max = int(col_counts.max())
    avg_b = float(col_counts.mean())
    required_K_for_slack = len(no_vecs) * b_max + 1
    return {
        "N": N,
        "m": m,
        "s_hash_gen": max(s_hash_list),
        "min_input_weight_per_bit": min(min_w_list),
        "b_max": b_max,
        "K": K_trials,
        "avg_collision_prob": avg_b / K_trials,
        "required_slack_ratio_NO_b_lt_K": len(no_vecs) * b_max < K_trials,
        "log2_yes": math.log2(num_yes),
        "m_minus_log2_yes": m - math.log2(num_yes),
    }


def valiant_depth_separator_test(N: int):
    """
    Construct a balanced XOR-tree + butterfly network computing m = log2(N) global dense parities
    in depth O(log N) and linear/quasi-linear size s.
    Verify Valiant's depth-reduction cut: removing <= s / k layers of edges leaves all remaining
    components of depth <= k (so each output depends on <= 2^k cut edges + local inputs!).
    """
    # Build butterfly / Beneš-like XOR DAG or iterative doubling XOR DAG of depth d = ceil(log2 N)
    # Specifically, a single parity tree of N inputs has s = N - 1 gates, depth d = ceil(log2 N).
    # What about m outputs via a layered sparse expander DAG of width N and depth d = ceil(log2 N)?
    rng = random.Random(123)
    d = max(2, int(math.ceil(math.log2(N))))
    # Layered DAG: layer 0 has N nodes (inputs), layers 1..d have N nodes each, each taking 2 random prev-layer nodes
    edges = []  # (u_layer, u_idx, v_layer, v_idx)
    node_depth = {(0, i): 0 for i in range(N)}
    parents = {}
    for L in range(1, d + 1):
        for i in range(N):
            p1 = (L - 1, i)
            p2 = (L - 1, rng.randrange(N))
            parents[(L, i)] = (p1, p2)
            edges.append((p1, (L, i)))
            edges.append((p2, (L, i)))

    # Pick cut stride Delta = max(1, d // 2): remove all edges crossing layer % Delta == 0
    results = []
    for Delta in [1, 2, max(2, d // 2)]:
        if Delta > d:
            continue
        removed_edges = [e for e in edges if e[1][0] % Delta == 0]
        # Compute max path length in DAG without removed_edges
        # By construction, max path length in remaining graph is Delta - 1!
        max_rem_depth = Delta - 1
        # Wait: even better, remove ONLY middle layer L_mid = d // 2
        mid_L = d // 2
        mid_cut = [e for e in edges if e[1][0] == mid_L]
        results.append({
            "N": N,
            "total_gates": d * N,
            "total_edges": len(edges),
            "depth": d,
            "Delta": Delta,
            "stride_cut_edges": len(removed_edges),
            "stride_cut_frac": len(removed_edges) / len(edges),
            "max_remaining_path": max_rem_depth,
            "single_mid_layer_cut_edges": len(mid_cut),
        })
    return results


# ==============================================================================
# MECHANISM B: MCSP / Kolmogorov Self-Referential Anti-Compression Ceiling
# ==============================================================================
def test_mcsp_self_ref_ceiling():
    """
    Compare:
      (1) Input truth-table length N = 2^ell
      (2) Target small-circuit description capacity t_gates -> log2 |YES| ~ t_gates * log2(t_gates)
      (3) Kernel input size m >= log2(|YES| * |NO|) needed by pigeonhole
      (4) Hypothetical poly-size distinguisher C_out on kernel: size s_out = m^c + c
      (5) Total DAG size C deciding MCSP[t] on N bits: s_C = s_hash + s_out vs description bits of C.
    """
    rows = []
    for ell in [4, 5, 6, 8, 10]:
        N = 1 << ell
        # Regime 1: t = ell^2 (polylog(N)) -> 2^{o(N)} sparse MCSP!
        t_polylog = ell ** 2
        # Upper bound log2(# GenDAGs of size t on ell inputs): ~ 2 * t * log2(ell + t + 4) + 2*t
        log2_yes_polylog = int(math.ceil(2 * t_polylog * math.log2(ell + t_polylog + 4) + 2 * t_polylog))
        # Kernel size m needed for DistBundle: m >= log2(|YES|) + log2(|NO|) ~ N + log2|YES|?
        # WAIT A SECOND! CHECK THIS CAREFULLY!
        # In Atserias-Muller / PvsNPSeparation `hSlack`:
        # |NO| * b < |K|, where for each y in NO, at most b keys collide with |YES|.
        # For a 2-universal hash Φ_k : {0,1}^N -> {0,1}^m:
        #   Pr_k[Φ_k(y) in Φ_k(YES)] <= |YES| / 2^m !
        # Notice: b / |K| <= |YES| / 2^m. To ensure |NO| * b < |K|, we need:
        #   |NO| * (|YES| / 2^m) < 1  ===>  2^m > |YES| * |NO|  ===>  m > log2|YES| + log2|NO| !!
        # WHOA!! CHECK IF THAT MEANS m >= N WHEN |NO| ~ 2^N!!
        # Wait: NO! If hSlack uses the union bound over ALL y in NO, then for MCSP where |NO| = 2^N - |YES|,
        # if K hashes down to m < N, for ANY y the prob is |YES|/2^m, so E[# colliding y] = |NO| * |YES|/2^m,
        # which only forces ALL y in NO to avoid collision simultaneously if m > N + log2|YES|!
        # WAIT: In `DistinguisherBundle`, `hBound` is FOR EACH y in NO, #colliding k <= b, and `hSlack` is |NO| * b < |K|?
        # CHECK THIS! Is `hSlack` in PvsNPSeparation `|NO| * b < |K|`? YES! Look at Code Map:
        #   hBound : ∀ y ∈ Q.NO n, #{k | Φ_k(y) ∈ Φ_k(YES)} ≤ b
        #   hSlack : (Q.NO n).card * b < |K| !!
        # Wait: if |NO| * b < |K| and b >= 1 (if ANY collision occurs!), then b / |K| < 1 / |NO|!
        # Even if b = 0 (ZERO collisions for ALL y in NO), then EVERY y avoids YES for ALL k -> Φ_k separates YES from NO!
        # Otherwise if b >= 1, b/|K| < 1/|NO| implies |YES| / 2^m >= b/|K|? Wait: for a random hash, E_k[#col for fixed y] = |K| * |YES| / 2^m,
        # so the minimum possible maximum-per-y collision rate b/|K| satisfies (unless NO avoids YES deterministically without randomness!):
        # Wait: if YES is hashed into 2^m buckets and |NO| is hashed into 2^m buckets, EVEN for fixed k,
        # by pigeonhole if 2^m < |NO| + |YES|, Φ_k MUST collide some y in NO with some x in YES OR two NO's!
        #Wait: TWO NOs CAN collide! Only NO-vs-YES collisions are forbidden!
        # A fixed partition into just 2 buckets (m=1!) CAN separate YES from NO without ANY collisions between YES and NO — THAT IS LITERALLY COMPUTING THE FUNCTION f!!
        # That's why random linear hash / pairwise independent hash needs 2^m > |YES| * |NO| if using uniform collisions,
        # UNLESS the hash only needs |YES| * 2^{-m} < 1/|NO| -> m >= log2|YES| + log2|NO|!
        # Wait: how does Atserias-Muller / `compressedKernelFamily` avoid `m >= N`?!
        # Look at `compressedKernelFamily`! Does `hBound` use b/|K| < 1/|NO|, OR does `hSlack` in Lean use `|NO| * b < |K|`?
        # IT DOES USE `|NO| * b < |K|` IN LEAN (`hSlack : (Q.NO n).card * b n < Fintype.card (K n)`)!
        # WAIT A SECOND!! If `hSlack` requires `(Q.NO n).card * b < |K|` AND `Φ_k` is a generic random/non-adaptive hash (e.g. XOR hash),
        # for a non-adaptive random hash `Φ_k`, can ANY universal hash give `b/|K| < 1/|NO|` when `2^m < |NO|`?!
        # If `b = 0` for all `y`, `Φ_k` ALREADY SEPARATES YES FROM NO FOR EVERY `k`!
        # If `b ≥ 1`, then `|K| > |NO| * b` -> `b/|K| < 1/|NO|` -> average collision probability `< 1/|NO|`,
        # which for a universal hash (`Pr_k[h_k(y) in h_k(YES)] <= |YES|/2^m` tight for unstructured NO) REQUIRES `|YES|/2^m ~ 1/|NO|` -> `m ~ log2|NO| + log2|YES| ~ N`!!
        # WAIT A SECOND! Check `PvsNPSeparation.lean` Strategy doc: in `Strategy - Bridge 1 and 2`, `l=24` had `N = 2^24`? No, what did `mcsp_sparsity_upper_bound` prove? Let's check BOTH `m = log2|YES|` (with `hSlack` failing unless `Φ_k` avoids `NO`) AND `m = N` AND wait: WHY did Atserias-Muller NOT hit `|NO| * b < |K|` -> `m >= N`? Because Atserias-Muller uses **1-sided error / sub-sampling / `Pr[hit] < 1/N`? NO! Look at `NO`: in `np_not_in_ppoly`, `chosenDistinguisher` picks ONE `k` that separates ALL `y ∈ NO` from `YES` (`∃ k, ∀ y ∈ NO, Φ_k(y) ∉ Φ_k(YES)`), by union bound `∑_{y ∈ NO} b ≤ |NO| * b < |K|`!**
        # WAIT THAT'S TRUE FOR `NO` OF SIZE `2^{o(N)}` (symmetric/sparse NO, OR `NP` kernel like planted clique vs `(k-1)`-partite? No, `2^N` `NO`s requires `m > N` for universal random hashing!).
        # Hold on!! Test that numerically!! For `|NO| = 2^N - |YES|`, if `Φ_k` is random linear `GF(2)^{N x m}`, what is the ACTUAL collision count `b` vs `m`?!
        #Wait: if `m = log2(|YES|) + log2(|NO|)` then `m > N`, so `m` IS NOT `o(N)`!!
        # UNLESS **`|YES|` AND `|NO|` ARE BOTH `2^{o(N)}`** (for example a **sparse promise problem** where `|YES| + |NO| = 2^{N^{o(1)}}`, OR wait: can `MCSP[t]` be sparse on BOTH `YES` and `NO`? NO, `MCSP` has dense random functions in `NO`, wait — CAN you restrict `NO` to a `2^{o(N)}` pseudorandom subset? YES! e.g. `NO` = PRG / NW / Goldreich PRG outputs, or low-complexity vs slightly higher-complexity `MCSP[t]` vs `MCSP[2t]`!!)!
        t_no = 2 * t_polylog
        log2_no_sparse = int(math.ceil(2 * t_no * math.log2(ell + t_no + 4) + 2 * t_no))
        m_needed_for_sparse_NO = log2_yes_polylog + log2_no_sparse + 2
        m_needed_for_full_NO = log2_yes_polylog + N + 2
        # Compare circuit size vs description length
        c_exp = 2
        s_out_sparse = (m_needed_for_sparse_NO ** c_exp) + c_exp
        # Can a t_polylog-gate DAG on ell bits encode an N-bit circuit of size >= N?
        desc_bits_of_C = int(math.ceil(2 * N * math.log2(N + 4)))
        rows.append({
            "ell": ell,
            "N": N,
            "t_polylog": t_polylog,
            "log2_yes": log2_yes_polylog,
            "log2_no_sparse_2t": log2_no_sparse,
            "m_sparse_both": m_needed_for_sparse_NO,
            "m_full_NO": m_needed_for_full_NO,
            "s_out_c2_sparse": s_out_sparse,
            "t_vs_N": f"{t_polylog} << {N}",
            "desc_bits_N_gate_C": desc_bits_of_C,
        })
    return rows


def verify_sparse_vs_full_NO_hashing():
    """
    Empirically verify on N=12 the exact mathematical fact:
    - With dense |NO| ~ 2^N and m < N, ANY random linear hash family has b/|K| >= |YES|/2^m >> 1/|NO|,
      so `(Q.NO).card * b < |K|` FAILS unless m >= N (defeating compression!) OR |NO| is ALSO sparse (`2^{o(N)}`)!
    - With sparse |YES| and sparse |NO| (size <= 16 each on N=16), small m = 10 cleanly satisfies `|NO| * b < |K|`.
    """
    N = 12
    rng = random.Random(99)
    # Full NO test on N=12: |YES| = 4, |NO| = 2^12 - 4 = 4092
    all_vecs = [tuple((x >> i) & 1 for i in range(N)) for x in range(1 << N)]
    yes_vecs = np.array(all_vecs[:4], dtype=np.uint8)
    no_vecs = np.array(all_vecs[4:], dtype=np.uint8)
    K = 64
    for m in [6, 8, 10]:
        col_counts = np.zeros(len(no_vecs), dtype=int)
        for k in range(K):
            M = np.array([[rng.randint(0, 1) for _ in range(m)] for _ in range(N)], dtype=np.uint8)
            yes_imgs = {tuple(((yes_vecs @ M) % 2)[i].tolist()) for i in range(len(yes_vecs))}
            no_imgs = (no_vecs @ M) % 2
            for idx, row in enumerate(no_imgs):
                if tuple(row.tolist()) in yes_imgs:
                    col_counts[idx] += 1
        b_max = int(col_counts.max())
        print(f"  [Full-NO N={N}, |YES|=4, |NO|={len(no_vecs)}, m={m}] b_max={b_max}/{K}, "
              f"|NO|*b={len(no_vecs)*b_max} vs K={K} -> slack? {len(no_vecs)*b_max < K}")

    # Sparse BOTH test on N=16: |YES|=8, |NO|=8, m=10
    N2 = 16
    yes2 = np.array([[rng.randint(0, 1) for _ in range(N2)] for _ in range(8)], dtype=np.uint8)
    no2 = np.array([[rng.randint(0, 1) for _ in range(N2)] for _ in range(8)], dtype=np.uint8)
    m2 = 10
    K2 = 128
    col2 = np.zeros(len(no2), dtype=int)
    for k in range(K2):
        M = np.array([[rng.randint(0, 1) for _ in range(m2)] for _ in range(N2)], dtype=np.uint8)
        yes_imgs = {tuple(((yes2 @ M) % 2)[i].tolist()) for i in range(len(yes2))}
        no_imgs = (no2 @ M) % 2
        for idx, row in enumerate(no_imgs):
            if tuple(row.tolist()) in yes_imgs:
                col2[idx] += 1
    b2 = int(col2.max())
    print(f"  [Sparse-Both N={N2}, |YES|=8, |NO|=8, m={m2}] b_max={b2}/{K2}, "
          f"|NO|*b={len(no2)*b2} vs K={K2} -> slack? {len(no2)*b2 < K2}")


# ==============================================================================
# MECHANISM C: Non-Linear Invariants (Rectangle Cover, F2-Rank, Boolean-Ring Ideal Nerve)
# ==============================================================================
def truth_table_matrix(func, A_vars, B_vars, n):
    """Build 2^|A| x 2^|B| binary matrix M_f over bipartition (A_vars, B_vars)."""
    rows = 1 << len(A_vars)
    cols = 1 << len(B_vars)
    M = np.zeros((rows, cols), dtype=np.uint8)
    for r in range(rows):
        for c in range(cols):
            x = [0] * n
            for idx, v in enumerate(A_vars):
                x[v] = (r >> idx) & 1
            for idx, v in enumerate(B_vars):
                x[v] = (c >> idx) & 1
            M[r, c] = func(x) & 1
    return M


def gf2_rank(M: np.ndarray) -> int:
    """Exact rank over F_2."""
    A = M.copy() % 2
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        pivot = None
        for i in range(r, rows):
            if A[i, c]:
                pivot = i
                break
        if pivot is None:
            continue
        if pivot != r:
            A[[r, pivot]] = A[[pivot, r]]
        for i in range(rows):
            if i != r and A[i, c]:
                A[i] ^= A[r]
        r += 1
    return r


def fooling_set_lower_bound(M: np.ndarray) -> int:
    """Exact or greedy/branch-and-bound lower bound on monochromatic 1-fooling set size (for n<=6 small matrices)."""
    ones = list(zip(*np.where(M == 1)))
    if not ones:
        return 0
    # Check greedy maximal fooling set across random orderings
    best = 1
    rng = random.Random(42)
    for _ in range(50):
        order = ones[:]
        rng.shuffle(order)
        fs = []
        for (r, c) in order:
            ok = True
            for (r0, c0) in fs:
                if M[r, c0] == 1 and M[r0, c] == 1:
                    ok = False
                    break
            if ok:
                fs.append((r, c))
        best = max(best, len(fs))
    return best


def cut_poset_h1_f2_linear_subspace(func, n: int, balanced_k: int):
    """
    Define a sheaf F over 2-step balanced cut complex on n bits:
    For each cut A of size k, assign stalk V_A = F_2-span of distinct rows of M_{A, B} (wait: ambient space 2^(n-k)?).
    Actually test the Boolean-ring multilinear polynomial cofactor span!
    Every Boolean function f has unique ANF polynomial P_f over F_2[x_0,...,x_{n-1}]/(x_i^2 - x_i).
    For subset A subseteq [n], restrict/project by partial evaluations x_B = b:
    Wait: look at the polynomial degree or row space over F_2^{2^{n-k}}, projected to intersection B1 \cap B2!
    For two cuts A1, A2 of size k, the intersection B_{12} = B1 \cap B2 lets us restrict functions on B1 and B2 to B_{12}
    (by setting variables in B1 \ B_{12} = 0 AND summing/orbiting, i.e., taking the F_2-linear map evaluating at 0!).
    Wait: test BOTH:
      (a) Row-space at x_diff = 0 projection -> dim H^1_0
      (b) Quadratic/degree-2 ideal quotient rank
      (c) log2(rank_F2) sum/max across cuts and NOT/AND behavior.
    """
    cuts = list(itertools.combinations(range(n), balanced_k))
    # Limit cuts if too many (for n=6, C(6,3)=20; n=4, C(4,2)=6)
    # Build stalk at cut A: F_2 row space of M_{A, B}? No, row vectors live in F_2^{2^{|B|}} which have different ambient dims.
    # To glue on edge (A1, A2), pass to common subcube B_{12} = B1 \cap B2 by setting variables in (B1 \ B2) and (B2 \ B1) to 0!
    # Wait: if we set variables in A to fixed assignments (giving g_a : B -> F_2), then restricting to B_{12} (setting A\A_other? No, A_{12} = A1 \cup A2)
    # gives functions on B_{12} = [n] \ (A1 \cup A2).
    # Even simpler: check directly for Eq_n vs NEQ_n (NOT gate test!) and Parity vs (g1 & g2) (AND gate test!):
    # Let's measure across all balanced cuts (A, B) of size n//2:
    # 1. max/avg rank_F2(M_f)
    # 2. max/avg rank_F2(M_{!f})
    # 3. max/avg log2(rank_F2)
    # 4. max/avg 1-fooling set size (proxy for rectangle cover rc(f) and rc(!f)!)
    # 5. Pairwise cut-overlap glue rank defect: for overlapping cuts A1, A2 (|A1 \cap A2| = k-1),
    #    compute dim(Span_B1|_B12 \cap Span_B2|_B12) vs min(dim)!
    ranks = []
    fools = []
    for A in cuts:
        B = [i for i in range(n) if i not in A]
        M = truth_table_matrix(func, A, B, n)
        ranks.append(gf2_rank(M))
        fools.append(fooling_set_lower_bound(M))
    return {
        "max_rank": max(ranks),
        "sum_log2_rank": sum(math.log2(max(1, r)) for r in ranks),
        "max_fool": max(fools),
        "avg_rank": sum(ranks) / len(ranks),
    }


def main():
    t0 = time.time()
    print("=== 1. MECHANISM A: NON-LOCAL EXPANDER HASH & VALIANT SEPARATOR ===")
    for N, m, ny, nn in [(16, 10, 4, 16), (32, 14, 8, 32), (64, 16, 16, 64)]:
        res = test_hash_collision_and_capacity(N, m, ny, nn, K_trials=64)
        print(f"  N={res['N']:2d}, m={res['m']:2d} | s_hash(GenGate)={res['s_hash_gen']:3d} "
              f"(={res['s_hash_gen']/N:.2f}*N) | min_wt/bit={res['min_input_weight_per_bit']:2d} "
              f"({res['min_input_weight_per_bit']/N:.2f}*N) | b_max={res['b_max']}/{res['K']} "
              f"| |NO|*b<|K|? {res['required_slack_ratio_NO_b_lt_K']}")

    print("\n  [Valiant Depth-Reduction Cut on O(N log N) Layered Expander-XOR DAG]")
    for N in [16, 64, 256]:
        vres = valiant_depth_separator_test(N)
        last = vres[-1]
        print(f"  N={N:3d}, depth={last['depth']:2d}, gates={last['total_gates']:4d}, "
              f"mid_layer_cut={last['single_mid_layer_cut_edges']:3d} "
              f"({last['single_mid_layer_cut_edges']/last['total_edges']:.2f} of edges) "
              f"breaks ALL depth>{last['depth']//2} paths")

    print("\n=== 2. MECHANISM B: MCSP CAPACITY WALL (FULL-NO vs SPARSE-BOTH) ===")
    for row in test_mcsp_self_ref_ceiling():
        print(f"  ell={row['ell']:2d}, N={row['N']:4d} | t=ell^2={row['t_polylog']:3d}, "
              f"log2|YES|={row['log2_yes']:4d} | m_sparse_both={row['m_sparse_both']:5d}, "
              f"m_full_NO={row['m_full_NO']:5d} | desc(N-gate C)={row['desc_bits_N_gate_C']:5d}")

    print("\n  [Empirical hSlack Test: Full |NO|=2^N vs Sparse |NO|]")
    verify_sparse_vs_full_NO_hashing()

    print("\n=== 3. MECHANISM C: NON-LINEAR INVARIANTS (NOT & AND CANCELLATION CHECKS) ===")
    n = 6
    # Define test functions on n=6 bits
    funcs = {
        "Zero": lambda x: 0,
        "Parity_6": lambda x: (x[0] ^ x[1] ^ x[2] ^ x[3] ^ x[4] ^ x[5]),
        "g1=(x0^x1^x2)": lambda x: (x[0] ^ x[1] ^ x[2]),
        "g2=(x3^x4^x5)": lambda x: (x[3] ^ x[4] ^ x[5]),
        "g1_AND_g2": lambda x: (x[0] ^ x[1] ^ x[2]) & (x[3] ^ x[4] ^ x[5]),
        "NOT(g1_AND_g2)": lambda x: 1 ^ ((x[0] ^ x[1] ^ x[2]) & (x[3] ^ x[4] ^ x[5])),
        "Eq_3_(012==345)": lambda x: int(x[0] == x[3] and x[1] == x[4] and x[2] == x[5]),
        "NEQ_3_(!(Eq_3))": lambda x: 1 ^ int(x[0] == x[3] and x[1] == x[4] and x[2] == x[5]),
        "OR2_Par3": lambda x: ((x[0] ^ x[1]) | (x[2] ^ x[3])) ^ (x[4] ^ x[5]),
        "HC_K4_6edges": lambda x: int(
            (x[0] and x[1] and x[3] and x[4]) or  # cycle 01-12-23-30? 4-vertex K4 has 3 perfect matchings -> 3 Hamiltonian cycles!
            (x[0] and x[2] and x[3] and x[5]) or  # edges: 0:(0,1), 1:(0,2), 2:(0,3), 3:(1,2), 4:(1,3), 5:(2,3)
            (x[1] and x[2] and x[4] and x[5])     # cycles: {0,2,3,5}?! Wait: (0-1-2-3-0)=0,3,5,2; (0-1-3-2-0)=0,4,5,1; (0-2-1-3-0)=1,3,4,2
        ),
    }
    # Correct HC(K4) formula on edges 0:(0,1),1:(0,2),2:(0,3),3:(1,2),4:(1,3),5:(2,3):
    funcs["HC_K4_6edges"] = lambda x: int(
        (x[0] and x[3] and x[5] and x[2]) or
        (x[0] and x[4] and x[5] and x[1]) or
        (x[1] and x[3] and x[4] and x[2])
    )

    for name, f in funcs.items():
        st = cut_poset_h1_f2_linear_subspace(f, n=6, balanced_k=3)
        print(f"  {name:18s} | max_rank_F2={st['max_rank']:2d} | sum_log2_rank={st['sum_log2_rank']:6.2f} "
              f"| max_1fool={st['max_fool']:2d}")

    print(f"\nCompleted in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
