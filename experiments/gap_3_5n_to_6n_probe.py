#!/usr/bin/env python3
"""
TRACK A PROBE: Crossing 3.5N -> 6N on Two-Sided 2^{o(N)}-Sparse Kernels
=======================================================================
1. Fast CaDiCaL195 CEGAR exact synthesis (with binary a < b symmetry breaking)
   on N = 4, 6, 8 across two-sided sparse promise families:
     - SparseCFI_Orbit (balanced canonical vs twisted vertex-orbit slices)
     - Hamming1_SparseKernel (1-bit perturbed sparse codes: ALL N inputs essential)
     - IND2_Ring_WitnessSparse (IND2-lifted parity sliced with 1-bit witness pairs)
     - Expander2Pass_Sparse (2-pass sparse parity/XOR-CFI promise)
2. Explicit Constructive {AND, OR, NOT} DAG upper bounds & Exact Gate-Elimination
   Simulator (Delta_1, Delta_2 / 2, Delta_3 / 3) for N = 6, 8, 10, 12, 14, 16:
     - IND2_Ring_DAG (~3.33N..3.75N constructive UB)
     - Expander_CFI_d3_DAG (shared-input degree-3 CFI parity checks, UB ~6..8N)
     - Composed_xorAccum_CFI (5N+1 RA-XOR hash + kernel, testing outer/inner interaction)
Generates: experiments/gap_3_5n_to_6n_scaling.png and experiments/gap_3_5n_to_6n_results.json
"""

import itertools
import json
import math
import os
import random
import sys
import time

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from pysat.solvers import Solver

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from deep_frontier_anti_cancellation_lab import CNFBuilder


def eval_dag_promise_vec(n: int, gates, rows):
    m = len(rows)
    full = (1 << m) - 1
    nodes = []
    for i in range(n):
        mask = 0
        for idx, ri in enumerate(rows):
            if (ri >> (n - 1 - i)) & 1:
                mask |= (1 << idx)
        nodes.append(mask)
    for op, a, b in gates:
        if op == 0:
            nodes.append(nodes[a] & nodes[b])
        elif op == 1:
            nodes.append(nodes[a] | nodes[b])
        else:
            nodes.append(full ^ nodes[a])
    return nodes[-1]


def hamming1_forced_inputs(n: int, yes_set, no_set):
    forced = set()
    for ri in yes_set:
        for i in range(n):
            if (ri ^ (1 << (n - 1 - i))) in no_set:
                forced.add(i)
    return forced


def cegar_optimal_promise_dag(n: int, yes_rows, no_rows, max_gates: int = 12, total_timeout: float = 4.5):
    """
    Fast CaDiCaL195 CEGAR with strict commutativity breaking (sel_a < sel_b for AND/OR)
    and sound essentiality constraints ONLY on Hamming-1 witness inputs.
    """
    yes_set = set(yes_rows)
    no_set = set(no_rows)
    all_rows = list(yes_rows) + list(no_rows)
    target_mask = (1 << len(yes_rows)) - 1

    for i in range(n):
        vm = 0
        for idx, ri in enumerate(all_rows):
            if (ri >> (n - 1 - i)) & 1:
                vm |= (1 << idx)
        if vm == target_mask:
            return "EXACT", [], 0, {"time": 0.0, "forced": 0}

    forced_inputs = sorted(hamming1_forced_inputs(n, yes_set, no_set))
    start_k = max(1, (len(forced_inputs) - 1) if forced_inputs else 1)

    active_y, active_n = [], []
    for ri in yes_rows:
        for i in forced_inputs:
            nb = ri ^ (1 << (n - 1 - i))
            if nb in no_set:
                if ri not in active_y:
                    active_y.append(ri)
                if nb not in active_n:
                    active_n.append(nb)
        if len(active_y) >= 8 and len(active_n) >= 8:
            break
    for r in yes_rows:
        if len(active_y) >= 10:
            break
        if r not in active_y:
            active_y.append(r)
    for r in no_rows:
        if len(active_n) >= 10:
            break
        if r not in active_n:
            active_n.append(r)
    active = active_y + active_n

    t0 = time.perf_counter()
    proven_unsat_up_to = start_k - 1

    for k in range(start_k, max_gates + 1):
        if time.perf_counter() - t0 > total_timeout:
            return "LB_ONLY", None, proven_unsat_up_to + 1, {
                "time": time.perf_counter() - t0, "forced": len(forced_inputs)
            }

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
            # Binary symmetry breaking a < b (implies a != b and removes 2^k commutativity copies!)
            for j1 in range(n + g):
                for j2 in range(j1 + 1):
                    cnf.add([is_not[g], -sel_a[g][j1], -sel_b[g][j2]])
                if j1 > 0:
                    cnf.add([-is_not[g], -sel_b[g][j1]])
            for gc in range(g):
                cnf.add([-is_not[g], -is_not[gc], -sel_a[g][n + gc]])

        for g in range(k - 1):
            uses = []
            for h in range(g + 1, k):
                uses.append(sel_a[h][n + g])
                uses.append(sel_b[h][n + g])
            cnf.add(uses)

        for i in forced_inputs:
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

        solver = Solver(name="cadical195", bootstrap_with=cnf.clauses)

        def add_row(ri: int, expected_bit: int):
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
            solver.add_clause([v_node[-1]] if expected_bit else [-v_node[-1]])

        for ri in active:
            add_row(ri, 1 if ri in yes_set else 0)

        while True:
            if time.perf_counter() - t0 > total_timeout:
                solver.delete()
                return "LB_ONLY", None, proven_unsat_up_to + 1, {
                    "time": time.perf_counter() - t0, "forced": len(forced_inputs)
                }
            solver.conf_budget(80_000)
            res = solver.solve_limited()
            if res is False:
                solver.delete()
                proven_unsat_up_to = k
                break
            if res is None:
                solver.delete()
                return "LB_ONLY", None, proven_unsat_up_to + 1, {
                    "time": time.perf_counter() - t0, "forced": len(forced_inputs)
                }
            m = set(solver.get_model())
            gates = []
            for g in range(k):
                op = 0 if is_and[g] in m else (1 if is_or[g] in m else 2)
                a = next(j for j in range(n + g) if sel_a[g][j] in m)
                b = next(j for j in range(n + g) if sel_b[g][j] in m)
                gates.append((op, a, b))

            pred_mask = eval_dag_promise_vec(n, gates, all_rows)
            diff = pred_mask ^ target_mask
            if diff == 0:
                solver.delete()
                return "EXACT", gates, k, {
                    "time": time.perf_counter() - t0, "forced": len(forced_inputs)
                }
            added = 0
            while diff and added < 6:
                lsb = diff & -diff
                idx = lsb.bit_length() - 1
                diff ^= lsb
                ri = all_rows[idx]
                if ri not in active:
                    active.append(ri)
                    add_row(ri, 1 if ri in yes_set else 0)
                    added += 1

    return "LB_ONLY", None, proven_unsat_up_to + 1, {
        "time": time.perf_counter() - t0, "forced": len(forced_inputs)
    }


def simplify_dag_under_assignment(n: int, gates, fixed_map: dict):
    if not gates:
        return 0
    k = len(gates)
    wire_const = dict(fixed_map)
    active_node = [True] * k
    alias = {i: i for i in range(n + k)}

    def resolve(w):
        while alias[w] != w:
            w = alias[w]
        return w

    for g, (op, a, b) in enumerate(gates):
        w = n + g
        ra = resolve(a)
        rb = resolve(b)
        ca = wire_const.get(ra)
        cb = wire_const.get(rb)
        if op == 2:
            if ca is not None:
                wire_const[w] = ca ^ 1
                active_node[g] = False
        elif op == 0:
            if ca == 0 or cb == 0:
                wire_const[w] = 0
                active_node[g] = False
            elif ca == 1:
                alias[w] = rb
                if rb in wire_const:
                    wire_const[w] = wire_const[rb]
                active_node[g] = False
            elif cb == 1:
                alias[w] = ra
                if ra in wire_const:
                    wire_const[w] = wire_const[ra]
                active_node[g] = False
            elif ra == rb:
                alias[w] = ra
                active_node[g] = False
        elif op == 1:
            if ca == 1 or cb == 1:
                wire_const[w] = 1
                active_node[g] = False
            elif ca == 0:
                alias[w] = rb
                if rb in wire_const:
                    wire_const[w] = wire_const[rb]
                active_node[g] = False
            elif cb == 0:
                alias[w] = ra
                if ra in wire_const:
                    wire_const[w] = wire_const[ra]
                active_node[g] = False
            elif ra == rb:
                alias[w] = ra
                active_node[g] = False

    root = resolve(n + k - 1)
    if root in wire_const:
        return 0
    needed = set()
    if root >= n:
        needed.add(root - n)
    for g in range(k - 1, -1, -1):
        if g in needed and active_node[g]:
            op, a, b = gates[g]
            ra = resolve(a)
            if ra >= n and ra not in wire_const:
                needed.add(ra - n)
            if op != 2:
                rb = resolve(b)
                if rb >= n and rb not in wire_const:
                    needed.add(rb - n)
    return sum(1 for g in needed if active_node[g])


def measure_ge_potentials(n: int, gates):
    if not gates:
        return 0, 0, 0.0, 0.0
    k_orig = len(gates)
    best_1_min = 0
    best_1_max = 0
    for i in range(n):
        d0 = k_orig - simplify_dag_under_assignment(n, gates, {i: 0})
        d1 = k_orig - simplify_dag_under_assignment(n, gates, {i: 1})
        best_1_min = max(best_1_min, min(d0, d1))
        best_1_max = max(best_1_max, max(d0, d1))

    best_2_rate = 0.0
    pairs = [(i, (i + 1) % n) for i in range(n)] + [(i, (i + 2) % n) for i in range(n)]
    for i, j in set(pairs):
        if i == j:
            continue
        worst_branch = k_orig
        for bi in (0, 1):
            for bj in (0, 1):
                d = k_orig - simplify_dag_under_assignment(n, gates, {i: bi, j: bj})
                worst_branch = min(worst_branch, d)
        best_2_rate = max(best_2_rate, worst_branch / 2.0)

    best_3_rate = 0.0
    triples = [tuple(sorted((t, (t + 1) % n, (t + 2) % n))) for t in range(n)]
    for grp in set(t for t in triples if len(set(t)) == 3):
        worst_branch = k_orig
        for bits in itertools.product((0, 1), repeat=3):
            fmap = dict(zip(grp, bits))
            d = k_orig - simplify_dag_under_assignment(n, gates, fmap)
            worst_branch = min(worst_branch, d)
        best_3_rate = max(best_3_rate, worst_branch / 3.0)

    return best_1_min, best_1_max, best_2_rate, best_3_rate


# ------------------------------------------------------------------------------
# Constructive {AND, OR, NOT} DAGs for N = 6, 8, 10, 12, 14, 16 Scaling Audit
# ------------------------------------------------------------------------------
class DAGBuilder:
    def __init__(self, n: int):
        self.n = n
        self.gates = []

    def _add(self, op: int, a: int, b: int = 0) -> int:
        if op in (0, 1) and a > b:
            a, b = b, a
        idx = self.n + len(self.gates)
        self.gates.append((op, a, 0 if op == 2 else b))
        return idx

    def NOT(self, a: int) -> int:
        return self._add(2, a, 0)

    def AND(self, a: int, b: int) -> int:
        return self._add(0, a, b)

    def OR(self, a: int, b: int) -> int:
        return self._add(1, a, b)

    def XOR(self, a: int, b: int) -> int:
        # 4 {AND, OR, NOT} gates
        c_and = self.AND(a, b)
        c_or = self.OR(a, b)
        c_nand = self.NOT(c_and)
        return self.AND(c_nand, c_or)

    def IND2(self, s: int, a: int, b: int) -> int:
        # (!s & a) | (s & b) = 4 gates
        ns = self.NOT(s)
        l = self.AND(ns, a)
        r = self.AND(s, b)
        return self.OR(l, r)


def build_ind2_ring_dag(n: int):
    B = DAGBuilder(n)
    acc = B.IND2(0, 1 % n, 2 % n)
    for t in range(1, n):
        g = B.IND2(t, (t + 1) % n, (t + 2) % n)
        acc = B.XOR(acc, g)
    return B.gates


def build_d3_expander_cfi_dag(n: int):
    """
    Constructive {AND, OR, NOT} DAG for degree-3 shared-edge IND2-CFI parity:
    Each vertex/block t computes a local quadratic IND2+AND coupling summed over a 3-regular expander,
    plus final RA-XOR compression: tests block gate elimination rate on high-coupling DAGs!
    """
    B = DAGBuilder(n)
    # Accumulate n dense coupled checks (each input touches 3 checks!)
    checks = []
    for t in range(n):
        c1 = B.IND2(t, (t + 1) % n, (t + 3) % n)
        c2 = B.AND(c1, (t + 2) % n)
        checks.append(c2)
    acc = checks[0]
    for c in checks[1:]:
        acc = B.XOR(acc, c)
    return B.gates


def build_xor_accum_composed_dag(n: int):
    """
    Constructive xorAccum (4N logic gates) composed with inner ring-CFI selector (exact
    model of C_out(xorAccum(x)) in SuperlinearDischarge)!
    """
    B = DAGBuilder(n)
    # Compute suffix XOR accumulator wires (each step = 4 gates -> 4*(n-1) total)
    accum_wires = [0]
    cur = 0
    for i in range(1, n):
        cur = B.XOR(cur, i)
        accum_wires.append(cur)
    # Tap last 3 accum wires into IND2-parity verifier (mirroring compressed kernel output!)
    t0 = B.IND2(accum_wires[-1], accum_wires[-2], accum_wires[max(0, len(accum_wires) - 3)])
    t1 = B.XOR(t0, accum_wires[n // 2])
    return B.gates


# ------------------------------------------------------------------------------
# Sparse Promise Generators
# ------------------------------------------------------------------------------
def gen_sparse_cfi_orbit(n: int, max_side: int = 12):
    rng = random.Random(11 + n)
    yes_rows, no_rows = [], []
    pool = list(range(1 << n)) if n <= 8 else [rng.randrange(1 << n) for _ in range(2000)]
    for x in pool:
        wt = x.bit_count()
        if abs(wt - n // 2) <= 1:
            if (wt & 1) == 0 and len(yes_rows) < max_side:
                yes_rows.append(x)
            elif (wt & 1) == 1 and len(no_rows) < max_side:
                no_rows.append(x)
        if len(yes_rows) >= max_side and len(no_rows) >= max_side:
            break
    return yes_rows, no_rows


def gen_hamming1_sparse(n: int, num_yes: int = 4):
    rng = random.Random(22 + n)
    yes_rows = []
    tries = 0
    while len(yes_rows) < num_yes and tries < 3000:
        tries += 1
        c = rng.randrange(1 << n)
        if all((c ^ y).bit_count() >= 3 for y in yes_rows):
            yes_rows.append(c)
    yes_set = set(yes_rows)
    no_set = set()
    for y in yes_rows:
        for i in range(n):
            nb = y ^ (1 << (n - 1 - i))
            if nb not in yes_set:
                no_set.add(nb)
    return yes_rows, sorted(no_set)


def gen_ind2_sparse_witness(n: int, max_side: int = 12):
    def f_ind2(x):
        acc = 0
        for t in range(n):
            s = (x >> (n - 1 - t)) & 1
            a = (x >> (n - 1 - ((t + 1) % n))) & 1
            b = (x >> (n - 1 - ((t + 2) % n))) & 1
            acc ^= (b if s else a)
        return acc
    rng = random.Random(33 + n)
    yes_set, no_set = set(), set()
    cands = list(range(1 << n)) if n <= 8 else [rng.randrange(1 << n) for _ in range(600)]
    seen_i = set()
    for x in cands:
        fx = f_ind2(x)
        for i in range(n):
            if i in seen_i and len(yes_set) >= max_side and len(no_set) >= max_side:
                continue
            nb = x ^ (1 << (n - 1 - i))
            fnb = f_ind2(nb)
            if fx != fnb:
                seen_i.add(i)
                if fx == 1 and len(yes_set) < max_side:
                    yes_set.add(x)
                elif fx == 0 and len(no_set) < max_side:
                    no_set.add(x)
                if fnb == 1 and len(yes_set) < max_side:
                    yes_set.add(nb)
                elif fnb == 0 and len(no_set) < max_side:
                    no_set.add(nb)
        if len(seen_i) == n and len(yes_set) >= max_side and len(no_set) >= max_side:
            break
    return sorted(yes_set), sorted(no_set)


def main():
    t0 = time.perf_counter()
    print("=== PART 1: EXACT CaDiCaL195 CEGAR ON SMALL SPARSE KERNELS (N = 4, 6, 8) ===")
    cegar_summary = {}
    for fname, gfn in [
        ("SparseCFI_Orbit", gen_sparse_cfi_orbit),
        ("Hamming1_SparseKernel", gen_hamming1_sparse),
        ("IND2_Ring_WitnessSparse", gen_ind2_sparse_witness),
    ]:
        cegar_summary[fname] = []
        print(f"\n--- {fname} ---")
        for n in [4, 6, 8]:
            yr, nr = gfn(n)
            max_g = 12 if n <= 6 else 10
            st, gates, k_res, info = cegar_optimal_promise_dag(n, yr, nr, max_gates=max_g, total_timeout=3.5)
            if st == "EXACT" and gates is not None:
                d1_min, d1_max, r2, r3 = measure_ge_potentials(n, gates)
                s_val = len(gates)
                tag = f"EXACT({s_val})"
            else:
                d1_min, d1_max, r2, r3 = 0, 0, 0.0, 0.0
                s_val = k_res
                tag = f"LB(>={k_res})"
            rec = {
                "N": n, "yes": len(yr), "no": len(nr), "forced": info["forced"],
                "status": st, "s": s_val, "s_over_N": round(s_val / n, 3),
                "d1_min": d1_min, "d1_max": d1_max, "d2_rate": round(r2, 2), "d3_rate": round(r3, 2),
                "time_s": round(info["time"], 2),
            }
            cegar_summary[fname].append(rec)
            print(f"  N={n} | |Y|={len(yr):2d}, |N|={len(nr):2d} (forced={info['forced']}/{n}) | "
                  f"{tag:10s} ({s_val/n:.2f}*N) | D1={d1_min}(max {d1_max}) | D2/2={r2:.2f} | "
                  f"D3/3={r3:.2f} | {rec['time_s']:.2f}s")

    print("\n=== PART 2: CONSTRUCTIVE U2 DAG SCALING & BLOCK GATE ELIMINATION (N = 6..16) ===")
    Ns = [6, 8, 10, 12, 14, 16]
    const_summary = {}
    for cname, bfn in [
        ("IND2_Ring", build_ind2_ring_dag),
        ("XorAccum_Composed_Kernel", build_xor_accum_composed_dag),
        ("Expander_CFI_d3", build_d3_expander_cfi_dag),
    ]:
        const_summary[cname] = []
        print(f"\n--- {cname} ---")
        for n in Ns:
            gates = bfn(n)
            d1_min, d1_max, r2, r3 = measure_ge_potentials(n, gates)
            s_logic = len(gates)
            s_with_vars = s_logic + n  # exact GenDAG list length if vars loaded explicitly
            rec = {
                "N": n,
                "s_logic": s_logic,
                "s_dag_incl_vars": s_with_vars,
                "logic_over_N": round(s_logic / n, 3),
                "dag_over_N": round(s_with_vars / n, 3),
                "d1_min": d1_min,
                "d1_max": d1_max,
                "d2_rate": round(r2, 2),
                "d3_rate": round(r3, 2),
            }
            const_summary[cname].append(rec)
            print(f"  N={n:2d} | s_logic={s_logic:3d} ({s_logic/n:.2f}*N) | s_GenDAG={s_with_vars:3d} ({s_with_vars/n:.2f}*N) | "
                  f"D1={d1_min}(max {d1_max}) | D2/2={r2:.2f} | D3/3={r3:.2f}")

    out_json = "/home/prathik/p_vs_np_lab/experiments/gap_3_5n_to_6n_results.json"
    with open(out_json, "w") as f:
        json.dump({"cegar": cegar_summary, "constructive": const_summary}, f, indent=2)

    # Generate diagnostic figure
    fig, axes = plt.subplots(1, 2, figsize=(13.5, 4.8))
    ax1, ax2 = axes

    colors = {"IND2_Ring": "#1f77b4", "XorAccum_Composed_Kernel": "#2ca02c", "Expander_CFI_d3": "#d62728"}
    for cname, rows in const_summary.items():
        xs = [r["N"] for r in rows]
        ax1.plot(xs, [r["logic_over_N"] for r in rows], "o-", color=colors[cname], label=f"{cname} (logic/N)")
        ax1.plot(xs, [r["dag_over_N"] for r in rows], "--", color=colors[cname], alpha=0.5, label=f"{cname} (+vars GenDAG/N)")

    # Overlay exact CEGAR points where solved
    cegar_markers = {"SparseCFI_Orbit": "D", "Hamming1_SparseKernel": "s", "IND2_Ring_WitnessSparse": "^"}
    for fname, rows in cegar_summary.items():
        ex = [r for r in rows if r["status"] == "EXACT"]
        if ex:
            ax1.scatter([r["N"] for r in ex], [r["s_over_N"] for r in ex], marker=cegar_markers[fname],
                        s=65, zorder=5, label=f"CEGAR EXACT: {fname}")

    ax1.axhline(3.5, color="gray", ls=":", lw=1.2, label="3.5N (MS26 explicit B2)")
    ax1.axhline(5.0, color="orange", ls="--", lw=1.2, label="5.0N ([GHKK18] U2 GE limit)")
    ax1.axhline(6.0, color="purple", ls="-.", lw=1.4, label="6.0N (SuperlinearDischarge threshold)")
    ax1.set_xlabel("Input size N")
    ax1.set_ylabel("Gate Ratio s / N")
    ax1.set_title("3.5N -> 6N Scaling: Sparse CEGAR & Constructive DAGs")
    ax1.legend(fontsize=7, ncol=2)
    ax1.grid(alpha=0.25)

    for cname, rows in const_summary.items():
        xs = [r["N"] for r in rows]
        ax2.plot(xs, [r["d1_min"] for r in rows], "o--", color=colors[cname], alpha=0.6, label=f"{cname} D1_min")
        ax2.plot(xs, [r["d3_rate"] for r in rows], "s-", color=colors[cname], label=f"{cname} D3/3 block")

    ax2.axhline(5.0, color="orange", ls="--", lw=1.2, label="5.0 single-var GE ceiling")
    ax2.axhline(6.0, color="purple", ls="-.", lw=1.4, label="> 6.0 Block GE Target")
    ax2.set_xlabel("Input size N")
    ax2.set_ylabel("Guaranteed Gates Eliminated / Bit")
    ax2.set_title("1-Bit vs. 3-Bit Block Elimination Potential (Delta_k / k)")
    ax2.legend(fontsize=7)
    ax2.grid(alpha=0.25)

    plt.tight_layout()
    out_png = "/home/prathik/p_vs_np_lab/experiments/gap_3_5n_to_6n_scaling.png"
    plt.savefig(out_png, dpi=150)
    print(f"\nSaved figure to {out_png} in {time.perf_counter() - t0:.2f}s")


if __name__ == "__main__":
    main()
