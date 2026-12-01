#!/usr/bin/env python3
"""
TRACK 1: SUPER-LINEAR CUT-INFORMATION & GATE SCALING EXPERIMENT (N = 6, 8, 10, 12, 14, 16)

Measures unrestricted {AND, OR, NOT} DAG synthesis bounds (CaDiCaL195 CEGAR exact s*(f_N)
and UNSAT lower bounds + verified constructive explicit DAG upper bounds) paired with
permutation- and NOT-invariant balanced wire-cut cofactor diversity (rowDiversity)
and synthesized DAG minimum/maximum border cut widths across:
  1. Family A: IND2-Ring-Parity (coupled non-linear 3-bit IND2(s, y0, y1) parity chain on N bits)
  2. Family B: OR2-Expander-Tseitin Valid (OR2-lifted even-degree Tseitin parity on simple graphs G_E, E = N/2)
  3. Family C: Disjoint IND2-Parity (exact 3m-bit anchor benchmarks for m = 2, 3, 4; N = 6, 9, 12)

Outputs numeric table, saves summary JSON/CSV log stdout, and generates
superlinear_trigger_scaling.png in experiments/.
"""

import itertools
import json
import math
import os
import sys
import time
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from pysat.solvers import Solver

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from deep_frontier_anti_cancellation_lab import (
    CNFBuilder,
    eval_circuit_all,
    analyze_dag_topology,
    tt_int_from_fn,
)


def all_inputs_essential(n: int, tt_int: int) -> bool:
    """Verify every input bit i in 0..n-1 flips f on at least one assignment."""
    for i in range(n):
        stride = 1 << (n - 1 - i)
        # Compare blocks where bit i is 0 vs 1
        found = False
        step = stride << 1
        for base in range(0, 1 << n, step):
            # slice integers
            low = (tt_int >> base) & ((1 << stride) - 1)
            high = (tt_int >> (base + stride)) & ((1 << stride) - 1)
            if low != high:
                found = True
                break
        if not found:
            return False
    return True


def is_monotone(n: int, tt_int: int) -> bool:
    """Check if tt_int represents a monotone Boolean function (no x<=y with f(x)>f(y))."""
    for i in range(n):
        stride = 1 << (n - 1 - i)
        step = stride << 1
        for base in range(0, 1 << n, step):
            low = (tt_int >> base) & ((1 << stride) - 1)
            high = (tt_int >> (base + stride)) & ((1 << stride) - 1)
            if (low & ~high) != 0:
                return False
    return True


def fast_balanced_cofactor_diversity(n: int, tt_int: int, max_samples: int = 40):
    """
    Fast vectorized NumPy measurement of rowDiversity over balanced bipartitions A | B
    (invariant to NOT gates and arbitrary input permutations).
    """
    N = 1 << n
    # Unpack truth table into uint8 array T[ri] = bit ri
    tt_bytes = tt_int.to_bytes(max(1, N // 8), byteorder="little")
    arr = np.frombuffer(tt_bytes, dtype=np.uint8)
    # bit k in little byte order matches bit ri
    T = np.unpackbits(arr, bitorder="little")[:N]

    half = n // 2
    other = n - half
    # Systematic + random balanced samples (up to max_samples)
    total_comb = math.comb(n, half)
    if total_comb <= max_samples:
        parts = list(itertools.combinations(range(n), half))
    else:
        rng = np.random.default_rng(20261129 + n)
        seen = set()
        # Always include canonical block split, even/odd split, half-swap
        anchors = [
            tuple(range(half)),
            tuple(range(0, n, 2))[:half],
            tuple(range(1, n, 2))[:half],
        ]
        parts = []
        for a in anchors:
            if len(a) == half and a not in seen:
                seen.add(a)
                parts.append(a)
        while len(parts) < max_samples:
            perm = tuple(sorted(rng.choice(n, size=half, replace=False).tolist()))
            if perm not in seen:
                seen.add(perm)
                parts.append(perm)

    u_grid = np.arange(1 << half, dtype=np.int32)[:, None]
    v_grid = np.arange(1 << other, dtype=np.int32)[:, None]

    min_rows = 1 << half
    max_rows = 0
    for partA in parts:
        partB = [i for i in range(n) if i not in partA]
        posA = [n - 1 - i for i in partA]
        posB = [n - 1 - i for i in partB]

        baseA = np.zeros(1 << half, dtype=np.int32)
        for idx, p in enumerate(posA):
            bit_mask = ((u_grid[:, 0] >> (half - 1 - idx)) & 1) << p
            baseA |= bit_mask

        baseB = np.zeros(1 << other, dtype=np.int32)
        for idx, p in enumerate(posB):
            bit_mask = ((v_grid[:, 0] >> (other - 1 - idx)) & 1) << p
            baseB |= bit_mask

        mat = T[baseA[:, None] | baseB[None, :]]  # shape (2^half, 2^other)
        # Pack rows along axis=1 into uint64 chunks when possible, or np.unique directly
        if other >= 8:
            packed = np.packbits(mat, axis=1)
            # Treat packed row bytes as structured dtype void
            dt = np.dtype((np.void, packed.shape[1]))
            n_uniq = np.unique(np.ascontiguousarray(packed).view(dt)).size
        else:
            dt = np.dtype((np.void, mat.shape[1]))
            n_uniq = np.unique(np.ascontiguousarray(mat).view(dt)).size

        if n_uniq < min_rows:
            min_rows = n_uniq
        if n_uniq > max_rows:
            max_rows = n_uniq

    return min_rows, max_rows, math.log2(min_rows), math.log2(max_rows)


def cegar_optimal_dag_fast(n: int, tt_int: int, max_gates: int,
                           per_k_timeout: float = 6.0, seed_rows=None):
    """
    Sound CaDiCaL195 CEGAR exact {AND, OR, NOT} DAG synthesizer using the exact
    proven wire-slot lower bound (when all_inputs_essential holds: b >= n - 1,
    and if non-monotone u >= 1 -> k >= n) PLUS explicit active-input constraints.
    """
    N = 1 << n
    full = (1 << N) - 1
    if tt_int == 0 or tt_int == full:
        return "EXACT", [], 0, {"time": 0.0, "rows": 1}

    ess = all_inputs_essential(n, tt_int)
    mono = is_monotone(n, tt_int)
    # Mathematically verified start_k from fanin accounting (N + k - 1 <= 2b + u => b >= N-1; non-monotone => u >= 1 => k >= N)
    start_k = (n if (ess and not mono) else (n - 1 if ess else 1))
    start_k = max(1, start_k)

    # Generate diverse seed rows without O(2^n) scan
    rng = np.random.default_rng(42 + n)
    ones, zeros = [], []
    probe_indices = list(range(min(64, N)))
    if N > 64:
        probe_indices += rng.integers(0, N, size=min(4096, N)).tolist()
        # Flip each single bit around a base pattern for essentiality witnesses
        for b_idx in range(n):
            probe_indices.append(1 << b_idx)
            probe_indices.append((N - 1) ^ (1 << b_idx))
    for ri in probe_indices:
        ri = int(ri) % N
        bit = (tt_int >> ri) & 1
        if bit == 1 and len(ones) < 12 and ri not in ones:
            ones.append(ri)
        elif bit == 0 and len(zeros) < 12 and ri not in zeros:
            zeros.append(ri)
    active = sorted(set((seed_rows or []) + ones[:10] + zeros[:10]))

    t0 = time.perf_counter()
    proven_unsat_up_to = start_k - 1

    for k in range(start_k, max_gates + 1):
        cnf = CNFBuilder()
        is_and = [cnf.var() for _ in range(k)]
        is_or = [cnf.var() for _ in range(k)]
        is_not = [cnf.var() for _ in range(k)]
        sel_a = [[cnf.var() for _ in range(n + g)] for g in range(k)]
        sel_b = [[cnf.var() for _ in range(n + g)] for g in range(k)]

        for g in range(k):
            cnf.exactly_one([is_and[g], is_or[g], is_not[g]])
            cnf.exactly_one(sel_a[g])
            cnf.exactly_one(sel_b[g])
            for j1 in range(n + g):
                for j2 in range(j1 + 1):
                    cnf.add([is_not[g], -sel_a[g][j1], -sel_b[g][j2]])
                if j1 > 0:
                    cnf.add([-is_not[g], -sel_b[g][j1]])
            for gc in range(g):
                cnf.add([-is_not[g], -is_not[gc], -sel_a[g][n + gc]])

        # Dead-gate elimination: every internal gate g < k - 1 used at least once later
        for g in range(k - 1):
            uses = []
            for h in range(g + 1, k):
                uses.append(sel_a[h][n + g])
                uses.append(sel_b[h][n + g])
            cnf.add(uses)

        # Essential input fanout >= 1 (sound when ess is True; avoids dummy NOT sel_b[g][0])
        if ess:
            for i in range(n):
                if i == 0:
                    uses = []
                    for g in range(k):
                        uses.append(sel_a[g][0])
                        ub0 = cnf.var()
                        cnf.add([-ub0, -is_not[g]])
                        cnf.add([-ub0, sel_b[g][0]])
                        uses.append(ub0)
                    cnf.add(uses)
                else:
                    uses = []
                    for g in range(k):
                        uses.append(sel_a[g][i])
                        uses.append(sel_b[g][i])
                    cnf.add(uses)
        if not mono:
            cnf.add(is_not)  # At least one NOT gate must exist!

        solver = Solver(name="cadical195", bootstrap_with=cnf.clauses)
        t_k_start = time.perf_counter()

        def add_row(ri: int):
            v_node = [None] * n
            c_true = cnf.var()
            c_false = cnf.var()
            solver.add_clause([c_true])
            solver.add_clause([-c_false])
            for i in range(n):
                bit = (ri >> (n - 1 - i)) & 1
                v_node[i] = c_true if bit else c_false
            for g in range(k):
                va = cnf.var()
                vb = cnf.var()
                vg = cnf.var()
                for j in range(n + g):
                    if j < n:
                        bit = (ri >> (n - 1 - j)) & 1
                        if bit:
                            solver.add_clause([-sel_a[g][j], va])
                            solver.add_clause([-sel_b[g][j], vb])
                        else:
                            solver.add_clause([-sel_a[g][j], -va])
                            solver.add_clause([-sel_b[g][j], -vb])
                    else:
                        vj = v_node[j]
                        solver.add_clause([-sel_a[g][j], -vj, va])
                        solver.add_clause([-sel_a[g][j], vj, -va])
                        solver.add_clause([-sel_b[g][j], -vj, vb])
                        solver.add_clause([-sel_b[g][j], vj, -vb])
                solver.add_clause([-is_and[g], -vg, va])
                solver.add_clause([-is_and[g], -vg, vb])
                solver.add_clause([-is_and[g], vg, -va, -vb])
                solver.add_clause([-is_or[g], vg, -va])
                solver.add_clause([-is_or[g], vg, -vb])
                solver.add_clause([-is_or[g], -vg, va, vb])
                solver.add_clause([-is_not[g], -vg, -va])
                solver.add_clause([-is_not[g], vg, va])
                v_node.append(vg)
            out_bit = (tt_int >> ri) & 1
            solver.add_clause([v_node[-1]] if out_bit else [-v_node[-1]])

        for ri in active:
            add_row(ri)

        while True:
            if time.perf_counter() - t_k_start > per_k_timeout:
                solver.delete()
                return "LB_ONLY", None, proven_unsat_up_to + 1, {
                    "time": time.perf_counter() - t0, "rows": len(active),
                    "stopped_at_k": k, "start_k": start_k
                }
            solver.conf_budget(250_000)
            res = solver.solve_limited()
            if res is False:
                solver.delete()
                proven_unsat_up_to = k
                break
            if res is None:
                solver.delete()
                return "LB_ONLY", None, proven_unsat_up_to + 1, {
                    "time": time.perf_counter() - t0, "rows": len(active),
                    "stopped_at_k": k, "start_k": start_k
                }

            m = set(solver.get_model())
            gates = []
            for g in range(k):
                op = 0 if is_and[g] in m else (1 if is_or[g] in m else 2)
                a = next(j for j in range(n + g) if sel_a[g][j] in m)
                b = next(j for j in range(n + g) if sel_b[g][j] in m)
                gates.append((op, a, b))

            pred_int = eval_circuit_all(n, gates)
            diff = pred_int ^ tt_int
            if diff == 0:
                solver.delete()
                return "EXACT", gates, k, {
                    "time": time.perf_counter() - t0, "rows": len(active),
                    "start_k": start_k
                }

            added = 0
            while diff and added < 6:
                lsb = diff & -diff
                w = lsb.bit_length() - 1
                diff ^= lsb
                if w not in active:
                    active.append(w)
                    add_row(w)
                    added += 1

    return "LB_ONLY", None, proven_unsat_up_to + 1, {
        "time": time.perf_counter() - t0, "rows": len(active),
        "stopped_at_k": max_gates + 1, "start_k": start_k
    }


# ---------------------------------------------------------------------------
# Constructive {AND, OR, NOT} DAG builders for verified Upper Bounds (UB)
# ---------------------------------------------------------------------------

class DAGBuilder:
    def __init__(self, n: int):
        self.n = n
        self.gates = []  # (op, a, b): op 0=AND, 1=OR, 2=NOT (b=0)

    def _add(self, op: int, a: int, b: int = 0) -> int:
        if op in (0, 1) and a > b:
            a, b = b, a
        idx = self.n + len(self.gates)
        self.gates.append((op, a, 0 if op == 2 else b))
        return idx

    def NOT(self, a: int) -> int:
        return self._add(2, a, 0)

    def AND(self, a: int, b: int) -> int:
        if a == b:
            return a
        return self._add(0, a, b)

    def OR(self, a: int, b: int) -> int:
        if a == b:
            return a
        return self._add(1, a, b)

    def XOR(self, a: int, b: int) -> int:
        # 4-gate optimal XOR: (a | b) & !(a & b)
        or_ab = self.OR(a, b)
        and_ab = self.AND(a, b)
        nand_ab = self.NOT(and_ab)
        return self.AND(or_ab, nand_ab)

    def XNOR(self, a: int, b: int) -> int:
        return self.NOT(self.XOR(a, b))

    def IND2(self, s: int, y0: int, y1: int) -> int:
        # 4-gate IND2 = (s | y0) & (!s | y1) [verified exact minimum!]
        ns = self.NOT(s)
        c1 = self.OR(s, y0)
        c2 = self.OR(ns, y1)
        return self.AND(c1, c2)

    def XOR_tree(self, wires: list) -> int:
        cur = list(wires)
        while len(cur) > 1:
            nxt = []
            for i in range(0, len(cur) - 1, 2):
                nxt.append(self.XOR(cur[i], cur[i + 1]))
            if len(cur) % 2 == 1:
                nxt.append(cur[-1])
            cur = nxt
        return cur[0]

    def AND_tree(self, wires: list) -> int:
        cur = list(wires)
        while len(cur) > 1:
            nxt = []
            for i in range(0, len(cur) - 1, 2):
                nxt.append(self.AND(cur[i], cur[i + 1]))
            if len(cur) % 2 == 1:
                nxt.append(cur[-1])
            cur = nxt
        return cur[0]


def make_ind2_ring_parity(n: int):
    """
    Family A: N bits (even >= 6), m = N // 2 overlapping IND2 gadgets around cycle,
    combined via global XOR parity:
      XOR_{i=0}^{m-1} IND2(x_{2i}, x_{(2i+1)%N}, x_{(2i+2)%N}).
    Wait: since x_{2i} = selector, x_{2i+2} overlaps next selector cleanly!
    """
    assert n >= 6 and n % 2 == 0
    m = n // 2

    def fn(bits):
        res = 0
        for i in range(m):
            s = bits[(2 * i) % n]
            y0 = bits[(2 * i + 1) % n]
            y1 = bits[(2 * i + 2) % n]
            g = y1 if s else y0
            res ^= g
        return res

    db = DAGBuilder(n)
    # Note: we can reuse NOT(x_{2i}) only once per selector (still 4m + 4(m-1) = 4N - 4 gates!)
    gs = [db.IND2((2 * i) % n, (2 * i + 1) % n, (2 * i + 2) % n) for i in range(m)]
    db.XOR_tree(gs)
    tt = tt_int_from_fn(n, fn)
    assert eval_circuit_all(n, db.gates) == tt
    return f"IND2-Ring-Par({n}b)", n, tt, db.gates


def make_or2_tseitin_graph(n: int):
    """
    Family B: N = 2*E bits -> OR2-lifted even-degree Tseitin Valid parity check
    on connected 2-3-regular simple graphs with E = N/2 edges in {3,4,5,6,7,8}.
    """
    assert n in (6, 8, 10, 12, 14, 16)
    graphs = {
        6:  (3, [(0, 1), (1, 2), (2, 0)]),                                           # C3 (3 edges)
        8:  (4, [(0, 1), (1, 2), (2, 3), (3, 0)]),                                   # C4 (4 edges)
        10: (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]),                           # C5 (5 edges)
        12: (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]),                   # K4 (6 edges)
        14: (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2), (1, 3)]),           # C5 + 2 chords (7 edges)
        16: (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 3), (1, 4)]),   # C6 + 2 chords (8 edges)
    }
    V, edges = graphs[n]
    E = len(edges)
    assert 2 * E == n

    def fn(bits):
        e_vals = [bits[2 * e] | bits[2 * e + 1] for e in range(E)]
        for v in range(V):
            p = 0
            for e_idx, (u, w) in enumerate(edges):
                if u == v or w == v:
                    p ^= e_vals[e_idx]
            if p != 0:
                return 0
        return 1

    db = DAGBuilder(n)
    e_wires = [db.OR(2 * e, 2 * e + 1) for e in range(E)]
    # Only V - 1 independent parity equations are needed since sum of degrees = 2*E = 0 mod 2!
    eq_wires = []
    for v in range(V - 1):
        inc = [e_wires[ei] for ei, (u, w) in enumerate(edges) if u == v or w == v]
        par = db.XOR_tree(inc)
        eq_wires.append(db.NOT(par))
    db.AND_tree(eq_wires)
    tt = tt_int_from_fn(n, fn)
    assert eval_circuit_all(n, db.gates) == tt
    return f"OR2-Tseitin-G{E}({n}b)", n, tt, db.gates


def make_disjoint_ind2_par(n: int):
    """Family C: exact disjoint m = N // 3 blocks of 3-bit IND2 XORed together (N = 6, 9, 12)."""
    assert n % 3 == 0 and n >= 6
    m = n // 3

    def fn(bits):
        res = 0
        for i in range(m):
            b = 3 * i
            res ^= (bits[b + 2] if bits[b] else bits[b + 1])
        return res

    db = DAGBuilder(n)
    gs = [db.IND2(3 * i, 3 * i + 1, 3 * i + 2) for i in range(m)]
    db.XOR_tree(gs)
    tt = tt_int_from_fn(n, fn)
    assert eval_circuit_all(n, db.gates) == tt
    return f"Disjoint-IND2-Par({n}b)", n, tt, db.gates


def main():
    print("=" * 105)
    print("SUPER-LINEAR CUT-INFORMATION & GATE SCALING BENCHMARK (N = 6, 8, 10, 12, 14, 16)")
    print("=" * 105)

    specs = []
    for n in (6, 8, 10, 12, 14, 16):
        specs.append(("IND2-Ring-Par", make_ind2_ring_parity(n)))
    for n in (6, 8, 10, 12, 14, 16):
        specs.append(("OR2-Tseitin-Valid", make_or2_tseitin_graph(n)))
    for n in (6, 9, 12):
        specs.append(("Disjoint-IND2-Par", make_disjoint_ind2_par(n)))

    rows_out = []
    for fam, (name, n, tt, ub_gates) in specs:
        ess = all_inputs_essential(n, tt)
        mono = is_monotone(n, tt)
        ub = len(ub_gates)
        ub_topo = analyze_dag_topology(n, ub_gates)

        t0 = time.perf_counter()
        min_r, max_r, min_log, max_log = fast_balanced_cofactor_diversity(
            n, tt, max_samples=(40 if n >= 12 else 60)
        )
        div_t = time.perf_counter() - t0

        # Adjust solver cap & per-k timeout so small N find exact s* and larger N push UNSAT LB cleanly
        per_k = 10.0 if n <= 8 else (6.0 if n <= 12 else 4.0)
        max_g = ub - 1 if ub <= 16 else n + 3
        max_g = max(max_g, n + 2)
        status, exact_gates, val, stats = cegar_optimal_dag_fast(
            n, tt, max_gates=max_g, per_k_timeout=per_k
        )
        if status == "EXACT":
            lb = val
            ub_final = val
            topo_use = analyze_dag_topology(n, exact_gates)
        else:
            lb = val
            ub_final = ub
            topo_use = ub_topo

        density = bin(tt).count("1") / (1 << n)
        rec = {
            "family": fam,
            "name": name,
            "n": n,
            "essential": ess,
            "monotone": mono,
            "density": round(density, 4),
            "status": status,
            "lb": lb,
            "ub": ub_final,
            "lb_per_n": round(lb / n, 3),
            "ub_per_n": round(ub_final / n, 3),
            "min_row_div": min_r,
            "max_row_div": max_r,
            "min_log_row": round(min_log, 3),
            "max_log_row": round(max_log, 3),
            "dag_min_border": topo_use["min_border"],
            "dag_max_border": topo_use["max_border"],
            "dag_bipolar": topo_use["bipolar_wires"],
            "solver_time": round(stats["time"], 2),
            "div_time": round(div_t, 3),
        }
        rows_out.append(rec)
        tag = f"EXACT s*={lb}" if status == "EXACT" else f"LB >= {lb}, UB <= {ub_final}"
        print(
            f"{name:22s} | N={n:2d} | ess={str(ess):4s} | {tag:22s} | "
            f"LB/N={rec['lb_per_n']:.3f} | UB/N={rec['ub_per_n']:.3f} | "
            f"logRowDiv={rec['min_log_row']:.2f}/{rec['max_log_row']:.2f} | "
            f"DAGborder={rec['dag_min_border']}/{rec['dag_max_border']} | "
            f"t={rec['solver_time']:.2f}s"
        )

    out_json = os.path.join(os.path.dirname(os.path.abspath(__file__)), "superlinear_cut_scaling_results.json")
    with open(out_json, "w") as f:
        json.dump(rows_out, f, indent=2)

    # ------------------------------------------------------------------
    # Plot superlinear_trigger_scaling.png (3-panel publication figure)
    # ------------------------------------------------------------------
    fig, axes = plt.subplots(1, 3, figsize=(15.5, 4.8), dpi=160)
    plt.rcParams["font.size"] = 9.5

    # Panel 1: Normalized Gate Complexity s*/N (Certified LB/N vs Explicit UB/N + Known Barriers)
    ax = axes[0]
    fam_a = [r for r in rows_out if r["family"] == "IND2-Ring-Par"]
    fam_b = [r for r in rows_out if r["family"] == "OR2-Tseitin-Valid"]
    fam_c = [r for r in rows_out if r["family"] == "Disjoint-IND2-Par"]

    ns_a = [r["n"] for r in fam_a]
    ax.plot(ns_a, [r["ub_per_n"] for r in fam_a], "o--", color="#1d4ed8", alpha=0.8, label="IND2-Ring-Par UB/N")
    ax.plot(ns_a, [r["lb_per_n"] for r in fam_a], "s-", color="#1d4ed8", linewidth=2.0, label="IND2-Ring-Par LB/N (CaDiCaL)")
    ax.fill_between(ns_a, [r["lb_per_n"] for r in fam_a], [r["ub_per_n"] for r in fam_a], color="#3b82f6", alpha=0.12)

    ns_b = [r["n"] for r in fam_b]
    ax.plot(ns_b, [r["ub_per_n"] for r in fam_b], "^--", color="#059669", alpha=0.8, label="OR2-Tseitin UB/N")
    ax.plot(ns_b, [r["lb_per_n"] for r in fam_b], "D-", color="#059669", linewidth=2.0, label="OR2-Tseitin LB/N (CaDiCaL)")
    ax.fill_between(ns_b, [r["lb_per_n"] for r in fam_b], [r["ub_per_n"] for r in fam_b], color="#10b981", alpha=0.12)

    ns_c = [r["n"] for r in fam_c]
    ax.plot(ns_c, [r["lb_per_n"] for r in fam_c], "P:", color="#dc2626", linewidth=2.0, markersize=7, label="Disjoint-IND2-Par LB/N")

    ax.axhline(1.0, color="#6b7280", linestyle=":", linewidth=1.1, label="Linear Wire-Slot Floor (1.0N)")
    ax.axhline(3.5, color="#b45309", linestyle="-.", linewidth=1.2, label="MS26 B2 Record (3.5N)")
    ax.set_title("Unrestricted {AND,OR,NOT} Size / N Scaling")
    ax.set_xlabel("Input Length N")
    ax.set_ylabel("Gates / N (LB & Constructive UB)")
    ax.set_ylim(0.5, 4.1)
    ax.set_xticks([6, 8, 10, 12, 14, 16])
    ax.grid(True, alpha=0.25)
    ax.legend(fontsize=7.3, loc="upper right")

    # Panel 2: Permutation- & NOT-Invariant Balanced Cut Information (log2 rowDiversity)
    ax = axes[1]
    ax.plot(ns_a, [r["max_log_row"] for r in fam_a], "o--", color="#1d4ed8", alpha=0.75, label="IND2-Ring Max Cut log2(rows)")
    ax.plot(ns_a, [r["min_log_row"] for r in fam_a], "s-", color="#1d4ed8", linewidth=2.0, label="IND2-Ring Min Cut log2(rows)")
    ax.plot(ns_b, [r["max_log_row"] for r in fam_b], "^--", color="#059669", alpha=0.75, label="OR2-Tseitin Max Cut log2(rows)")
    ax.plot(ns_b, [r["min_log_row"] for r in fam_b], "D-", color="#059669", linewidth=2.0, label="OR2-Tseitin Min Cut log2(rows)")
    ax.plot(ns_a, [n / 2 for n in ns_a], "k:", linewidth=1.2, label="Max Theoretical N/2")
    ax.set_title("NOT- & Perm-Invariant Balanced Cut Information")
    ax.set_xlabel("Input Length N")
    ax.set_ylabel("log2(rowDiversity) Across Balanced Cuts")
    ax.set_xticks([6, 8, 10, 12, 14, 16])
    ax.grid(True, alpha=0.25)
    ax.legend(fontsize=7.3, loc="upper left")

    # Panel 3: Balanced Cut Width Ratio (min_log_row / (N/2)) & Observed DAG Border Fraction
    ax = axes[2]
    ax.plot(ns_a, [r["min_log_row"] / (r["n"] / 2) for r in fam_a], "s-", color="#1d4ed8", linewidth=2.0, label="IND2-Ring Min log2(rows) / (N/2)")
    ax.plot(ns_b, [r["min_log_row"] / (r["n"] / 2) for r in fam_b], "D-", color="#059669", linewidth=2.0, label="OR2-Tseitin Min log2(rows) / (N/2)")
    ax.plot(ns_a, [r["dag_min_border"] / r["n"] for r in fam_a], "o--", color="#7c3aed", linewidth=1.6, label="IND2-Ring Min DAG Border / N")
    ax.plot(ns_b, [r["dag_min_border"] / r["n"] for r in fam_b], "^--", color="#db2777", linewidth=1.6, label="OR2-Tseitin Min DAG Border / N")
    ax.set_title("Cut Bottleneck Survival vs. Adversarial Permutations")
    ax.set_xlabel("Input Length N")
    ax.set_ylabel("Normalized Cut Bit Ratio")
    ax.set_xticks([6, 8, 10, 12, 14, 16])
    ax.set_ylim(0.0, 1.05)
    ax.grid(True, alpha=0.25)
    ax.legend(fontsize=7.3, loc="lower left")

    plt.tight_layout()
    out_png = os.path.join(os.path.dirname(os.path.abspath(__file__)), "superlinear_trigger_scaling.png")
    fig.savefig(out_png, dpi=160)
    plt.close(fig)
    print(f"\nSaved plot to {out_png} and JSON to {out_json}")


if __name__ == "__main__":
    main()
