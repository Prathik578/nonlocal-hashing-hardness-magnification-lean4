#!/usr/bin/env python3
"""
DEEP FRONTIER LAB (Angles 1, 2, 3):
1. Angle 3 (CaDiCaL195 CEGAR Anti-Cancellation Discovery Lab):
   Synthesizes exact minimum unrestricted {AND, OR, NOT} DAGs across a graded
   sequence n = 4, 6, 8, 10, 12 (IND2-lifted Parity, OR2-lifted Parity, CFI/HC,
   Sparse-2Factor / Tseitin-Verify) and dissects the actual optimal circuits:
   - s*(f_n) or exact CaDiCaL UNSAT lower bound
   - AND / OR / NOT counts, max root-to-leaf NOT cancellation depth
   - Input & internal gate fan-out topology (% shared gates with fanout >= 2)
   - Minimum balanced cofactor diversity (invariant under NOT & permutations)
   - Synthesized DAG border-crossing wires & mixed-product depth
2. Angle 2 (Sparsity & Hardness Magnification Audit):
   Computes exact sparsity ratios log2|Q|/N separating dense Tseitin SAT
   from sparse CFI-Orbit / Canonical-SRG languages under Atserias-Muller (2025).
"""

import itertools
import math
import threading
import time
from collections import Counter
from pysat.solvers import Solver


class CNFBuilder:
    def __init__(self):
        self.top = 0
        self.clauses = []

    def var(self) -> int:
        self.top += 1
        return self.top

    def add(self, lits):
        self.clauses.append(list(lits))

    def exactly_one(self, lits):
        self.add(lits)
        for i in range(len(lits)):
            for j in range(i + 1, len(lits)):
                self.add([-lits[i], -lits[j]])


def eval_circuit_all(n: int, gates):
    """Bitwise vector evaluation over all 2^n inputs using Python big-ints."""
    N = 1 << n
    full = (1 << N) - 1
    nodes = []
    # Variable i alternates every 2^(n-1-i) blocks
    for i in range(n):
        period = 1 << (n - i)
        half = period >> 1
        # block of half zeros followed by half ones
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
    out = nodes[-1]
    return out


def cegar_optimal_dag(n: int, tt_int: int, max_gates: int = 12,
                      per_k_timeout: float = 12.0, seed_rows=None, start_k: int = 1):
    """
    Exact minimum unrestricted {AND, OR, NOT} DAG synthesizer using CaDiCaL195 CEGAR
    with dead-gate elimination + commutative input ordering + double-NOT pruning.
    Returns (status, gates_or_none, exact_lower_bound, stats_dict).
    """
    N = 1 << n
    full = (1 << N) - 1
    if tt_int == 0 or tt_int == full:
        return "EXACT", [], 0, {"time": 0.0, "rows": 1}
    for i in range(n):
        period = 1 << (n - i)
        half = period >> 1
        block = ((1 << half) - 1) << half
        m = 0
        shift = 0
        while shift < N:
            m |= (block << shift)
            shift += period
        if (m & full) == tt_int:
            return "EXACT", [("INPUT", i, i)], 0, {"time": 0.0, "rows": 1}

    ones = []
    zeros = []
    # Pick diverse initial rows cleanly without materializing giant 2^n lists if unnecessary
    for ri in range(N):
        bit = (tt_int >> ri) & 1
        if bit == 1 and len(ones) < 8:
            ones.append(ri)
        elif bit == 0 and len(zeros) < 8:
            zeros.append(ri)
        if len(ones) >= 8 and len(zeros) >= 8 and ri > 64:
            break
    # Also add complement/high-weight corners
    for ri in [N - 1, N - 2, (1 << (n // 2)) - 1, N - 1 - ((1 << (n // 2)) - 1)]:
        if 0 <= ri < N:
            if (tt_int >> ri) & 1:
                if ri not in ones:
                    ones.append(ri)
            else:
                if ri not in zeros:
                    zeros.append(ri)
    active = sorted(set((seed_rows or []) + ones[:8] + zeros[:8]))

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
            # For binary AND/OR: enforce a < b; for NOT: b = 0
            for j1 in range(n + g):
                for j2 in range(j1 + 1):
                    cnf.add([is_not[g], -sel_a[g][j1], -sel_b[g][j2]])
                if j1 > 0:
                    cnf.add([-is_not[g], -sel_b[g][j1]])
            # Anti-double-NOT (never optimal in unrestricted DAG):
            for gc in range(g):
                cnf.add([-is_not[g], -is_not[gc], -sel_a[g][n + gc]])

        # Dead-gate pruning: every gate g < k-1 must be used at least once later!
        for g in range(k - 1):
            uses = []
            for h in range(g + 1, k):
                uses.append(sel_a[h][n + g])
                uses.append(sel_b[h][n + g])
            cnf.add(uses)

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

        iters = 0
        while True:
            iters += 1
            if time.perf_counter() - t_k_start > per_k_timeout:
                solver.delete()
                return "LB_ONLY", None, proven_unsat_up_to + 1, {
                    "time": time.perf_counter() - t0, "rows": len(active), "stopped_at_k": k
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
                    "time": time.perf_counter() - t0, "rows": len(active), "stopped_at_k": k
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
                return "EXACT", gates, k, {"time": time.perf_counter() - t0, "rows": len(active)}

            # Extract up to 6 diverse counterexample rows via bit-scan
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
        "time": time.perf_counter() - t0, "rows": len(active), "stopped_at_k": max_gates + 1
    }


def analyze_dag_topology(n: int, gates):
    """Inspect AND/OR/NOT counts, max NOT-cancellation depth, fanout stats, XOR motifs."""
    if not gates or gates[0][0] == "INPUT":
        return {}
    k = len(gates)
    ands = sum(1 for op, _, _ in gates if op == 0)
    ors = sum(1 for op, _, _ in gates if op == 1)
    nots = sum(1 for op, _, _ in gates if op == 2)

    not_depth = [0] * (n + k)
    depth = [0] * (n + k)
    fanout = Counter()
    for idx, (op, a, b) in enumerate(gates):
        fanout[a] += 1
        if op != 2:
            fanout[b] += 1
            depth[n + idx] = 1 + max(depth[a], depth[b])
            not_depth[n + idx] = max(not_depth[a], not_depth[b])
        else:
            depth[n + idx] = 1 + depth[a]
            not_depth[n + idx] = 1 + not_depth[a]

    # Count shared internal gates (fanout >= 2) and multi-fanout inputs
    internal_fo2 = sum(1 for g in range(k - 1) if fanout[n + g] >= 2)
    max_input_fo = max((fanout[i] for i in range(n)), default=0)
    avg_input_fo = sum(fanout[i] for i in range(n)) / n

    # Detect De Morgan / cancellation hubs: gates feeding both polarity (directly or via NOT)
    not_inputs = set(a for op, a, _ in gates if op == 2)
    pos_uses = set()
    for op, a, b in gates:
        if op != 2:
            pos_uses.add(a)
            pos_uses.add(b)
    bipolar_wires = len(not_inputs & pos_uses)

    # Best/worst balanced cut border size across sampled/all partitions
    half = n // 2
    all_parts = list(itertools.combinations(range(n), half))
    if len(all_parts) > 120:
        step = max(1, len(all_parts) // 120)
        all_parts = all_parts[::step][:120]

    min_border = 10**9
    max_border = 0
    min_mix_d = 10**9
    for partA in all_parts:
        Aset = set(partA)
        side = [1 if i in Aset else 2 for i in range(n)]  # 1=L, 2=R, 3=Mixed
        md = [0] * (n + k)
        for idx, (op, a, b) in enumerate(gates):
            if op == 2:
                side.append(side[a])
                md[n + idx] = md[a]
            else:
                sa, sb = side[a], side[b]
                if sa == sb:
                    side.append(sa)
                    md[n + idx] = max(md[a], md[b])
                else:
                    side.append(3)
                    md[n + idx] = max(md[a], md[b]) + (1 if (sa == 3 and sb == 3) else 0)
        borderL, borderR = set(), set()
        for idx, (op, a, b) in enumerate(gates):
            if side[n + idx] == 3 and op != 2:
                for ch in (a, b):
                    if side[ch] == 1:
                        borderL.add(ch)
                    elif side[ch] == 2:
                        borderR.add(ch)
        btot = len(borderL) + len(borderR)
        min_border = min(min_border, btot)
        max_border = max(max_border, btot)
        min_mix_d = min(min_mix_d, md[-1])

    return {
        "ands": ands, "ors": ors, "nots": nots,
        "depth": depth[-1], "not_depth": not_depth[-1],
        "shared_gates_fo2": internal_fo2,
        "max_in_fo": max_input_fo, "avg_in_fo": avg_input_fo,
        "bipolar_wires": bipolar_wires,
        "min_border": min_border, "max_border": max_border,
        "min_mix_depth": min_mix_d,
    }


def balanced_cofactor_diversity(n: int, tt_int: int, max_samples: int = 80):
    """Compute min/max distinct row counts over balanced partitions A | B (invariant to NOT & perms)."""
    half = n // 2
    parts = list(itertools.combinations(range(n), half))
    if len(parts) > max_samples:
        step = max(1, len(parts) // max_samples)
        parts = parts[::step][:max_samples]

    other = n - half
    min_rows = 1 << half
    max_rows = 0
    for partA in parts:
        partB = [i for i in range(n) if i not in partA]
        posA = [n - 1 - i for i in partA]
        posB = [n - 1 - i for i in partB]
        rows_seen = set()
        # Only exact scan up to n <= 12 (4096 entries max!)
        for u in range(1 << half):
            base = 0
            for idx, p in enumerate(posA):
                if (u >> (half - 1 - idx)) & 1:
                    base |= (1 << p)
            sig = 0
            for v in range(1 << other):
                ri = base
                for idx, p in enumerate(posB):
                    if (v >> (other - 1 - idx)) & 1:
                        ri |= (1 << p)
                if (tt_int >> ri) & 1:
                    sig |= (1 << v)
            rows_seen.add(sig)
        min_rows = min(min_rows, len(rows_seen))
        max_rows = max(max_rows, len(rows_seen))
    return min_rows, max_rows, math.log2(min_rows), math.log2(max_rows)


def tt_int_from_fn(n: int, fn):
    res = 0
    for ri in range(1 << n):
        bits = tuple((ri >> (n - 1 - i)) & 1 for i in range(n))
        if fn(bits):
            res |= (1 << ri)
    return res


def format_gates(n: int, gates):
    names = [f"x{i}" for i in range(n)]
    lines = []
    for g, (op, a, b) in enumerate(gates):
        nm = f"g{g}"
        names.append(nm)
        if op == 0:
            lines.append(f"{nm}=({names[a]}&{names[b]})")
        elif op == 1:
            lines.append(f"{nm}=({names[a]}|{names[b]})")
        else:
            lines.append(f"{nm}=!{names[a]}")
    return "; ".join(lines)


def main():
    print("=" * 95)
    print("DEEP FRONTIER LAB (ANGLES 1, 2, 3): UNRESTRICTED P/poly BOTTLENECK DISCOVERY")
    print("=" * 95)

    def ind2(s, y0, y1):
        return y1 if s else y0

    benchmarks = [
        # n = 4
        ("OR2-Par d=2 (4b)", 4,
         lambda b: (b[0] | b[1]) ^ (b[2] | b[3]), 9, 8.0),
        ("IND2(3b)^x3 (4b)", 4,
         lambda b: ind2(b[0], b[1], b[2]) ^ b[3], 10, 8.0),
        # n = 6
        ("IND2-Par d=2 (6b)", 6,
         lambda b: ind2(b[0], b[1], b[2]) ^ ind2(b[3], b[4], b[5]), 12, 8.0),
        ("HC(K4) (6b)", 6,
         lambda b: (b[0] & b[3] & b[5] & b[2]) or (b[0] & b[4] & b[5] & b[1]) or (b[1] & b[3] & b[4] & b[2]), 10, 8.0),
        ("OR2-Tseitin-Even(C3) (6b)", 6,
         lambda b: ((b[0] | b[1]) ^ (b[2] | b[3]) ^ (b[4] | b[5])) == 0, 11, 8.0),
        # n = 8
        ("CFI-OR2-Cycle4-AND (8b)", 8,
         lambda b: ((b[0] | b[1]) & (b[2] | b[3])) ^ ((b[4] | b[5]) & (b[6] | b[7])), 11, 8.0),
        ("IND2x2+OR2-Par (8b)", 8,
         lambda b: ind2(b[0], b[1], b[2]) ^ ind2(b[3], b[4], b[5]) ^ (b[6] | b[7]), 11, 8.0),
        ("K4-2Match+2OR-Sparse (8b)", 8,
         lambda b: ((b[0] & b[1] & (b[2] | b[3])) or (b[4] & b[5] & (b[6] | b[7]))), 10, 8.0),
        # n = 10
        ("Sparse-C5-AND-IND2-OR (10b)", 10,
         lambda b: ind2(b[0], b[1], b[2]) & (b[3] | b[4]) & (b[5] | b[6]) & (b[7] ^ (b[8] | b[9])), 12, 8.0),
        ("OR2-Par d=5 Check (10b)", 10,
         lambda b: (b[0] | b[1]) ^ (b[2] | b[3]) ^ (b[4] | b[5]) ^ (b[6] | b[7]) ^ (b[8] | b[9]), 9, 6.0),
        # n = 12
        ("Sparse-K4-IND2-CFI (12b)", 12,
         lambda b: ind2(b[0], b[1], b[2]) & ind2(b[3], b[4], b[5]) & (b[6] | b[7]) & (b[8] | b[9]) & (b[10] | b[11]), 13, 8.0),
        ("IND2-Par d=4 (12b)", 12,
         lambda b: ind2(b[0], b[1], b[2]) ^ ind2(b[3], b[4], b[5]) ^ ind2(b[6], b[7], b[8]) ^ ind2(b[9], b[10], b[11]), 9, 6.0),
        ("OR2-K4-Tseitin-Valid (12b)", 12,
         # All 4 vertices of K4 satisfy local parity over x_e = (a_e | b_e), charges = (1,1,1,1)
         lambda b: (
             (((b[0] | b[1]) ^ (b[2] | b[3]) ^ (b[4] | b[5])) == 1) and
             (((b[0] | b[1]) ^ (b[6] | b[7]) ^ (b[8] | b[9])) == 1) and
             (((b[2] | b[3]) ^ (b[6] | b[7]) ^ (b[10] | b[11])) == 1)
         ), 9, 6.0),
    ]

    for name, n, fn, cap, tout in benchmarks:
        tt_int = tt_int_from_fn(n, fn)
        min_r, max_r, min_log, max_log = balanced_cofactor_diversity(n, tt_int)
        status, gates, val, stats = cegar_optimal_dag(n, tt_int, max_gates=cap, per_k_timeout=tout)
        if status == "EXACT":
            topo = analyze_dag_topology(n, gates)
            print(f"{name:28s} | n={n:2d} | s*={val:2d} | AND={topo['ands']} OR={topo['ors']} NOT={topo['nots']} "
                  f"| notD={topo['not_depth']} shFO2={topo['shared_gates_fo2']} maxInFO={topo['max_in_fo']} "
                  f"bipolar={topo['bipolar_wires']} | min/maxBorder={topo['min_border']}/{topo['max_border']} "
                  f"| minLogRowDiv={min_log:.2f} | t={stats['time']:.2f}s")
            print(f"    DAG: {format_gates(n, gates)}")
        else:
            print(f"{name:28s} | n={n:2d} | LB s*>={val:2d} (CaDiCaL UNSAT <={val-1}, stopped@{stats.get('stopped_at_k')}) "
                  f"| min/maxLogRowDiv={min_log:.2f}/{max_log:.2f} | t={stats['time']:.2f}s (rows={stats['rows']})")

    # Angle 2 Quantitative Sparsity & Magnification Scaling Table
    print("\n" + "=" * 95)
    print("ANGLE 2: SPARSITY & ATSERIAS-MULLER (2025) HARDNESS MAGNIFICATION AUDIT")
    print("=" * 95)
    for v in [6, 10, 25, 28, 64, 128]:
        N_adj = v * (v - 1) // 2
        # 1) Dense valid Tseitin solutions on fixed K_v: 2^(|E| - (v - 1))
        log_dense = N_adj - (v - 1)
        # 2) Canonical CFI Isomorphism Orbit Q_ISO(G) inside v-vertex graph encodings (<= v!)
        log_iso = sum(math.log2(i) for i in range(1, v + 1))
        # 3) Compressed cubic padding N_pad = v^3 (making v = N^{1/3}): sparsity = 2^{N^{1/3} log N} = 2^{o(N)}
        N_pad = v ** 3
        print(f"v={v:3d} | Edge-encoding N={N_adj:4d}: Dense Tseitin log2|Q|/N = {log_dense/N_adj:.3f} (NON-SPARSE!) | "
              f"ISO-Orbit log2(v!)={log_iso:7.1f} (frac=2^-{N_adj-log_iso:.1f}, log2|Q|/N={log_iso/N_adj:.3f}) | "
              f"Cubed N={N_pad:7d}: log2|Q|/N={log_iso/N_pad:.4f}")


if __name__ == "__main__":
    main()
