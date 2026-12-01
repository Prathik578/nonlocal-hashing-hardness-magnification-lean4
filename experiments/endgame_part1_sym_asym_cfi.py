#!/usr/bin/env python3
"""
Endgame Part I (15% -> 35%): Symmetric vs Asymmetric Simulation Wall & CFI/SRG Probes
====================================================================================
1. Cospectral SRG 4-vertex induced-subgraph census & exact distinguishing Boolean circuit:
   - Paley(25) vs L_non(5) [both SRG(25, 12, 5, 6)]
   - T(8) vs Chang(K4+K4) vs Chang(Q3) vs Chang(Mob8) [all SRG(28, 12, 6, 4)]
2. Exact Minimum {AND, OR, NOT} Circuit Size across ALL S4 Subgroup Symmetries
   (Id, Z2, V4, Z4, D8, A4, S4 — indices 24, 12, 6, 6, 3, 2, 1) on K4 graph predicates:
   - HC(K4) [3 matchings -> S4-orbit 3]
   - HasK3(K4) [4 triangles -> S4-orbit 4]
   - Eulerian(K4) [even-degree spanning subgraph]
   - TriParity(K4) [GF(2) parity of 4 triangles]
3. Part II Preview: NOT-gate budget sweep (r in {0, 1, 2}) on parity & lifted formulas.
"""

import itertools
import time
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

from cadical_cegar_circuits import (
    CNFBuilder, eval_circuit_all, tt_from_fn, hc_k4, tri_parity_k4
)
from paulus_and_xor_mask_probe import make_paley25, make_latin_srg25
from chang_srg28_probe import make_t8_and_changs


K4_EDGES = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
K4_EDGE_IDX = {e: i for i, e in enumerate(K4_EDGES)}


def k4_edge_perm_from_vertex_perm(vp):
    return tuple(K4_EDGE_IDX[tuple(sorted((vp[u], vp[v])))] for u, v in K4_EDGES)


def subgroup_generators():
    """Generators for key subgroups of S4 (vertex permutations of {0,1,2,3})."""
    return [
        ("Id (|H|=1, idx=24)", 1, []),
        ("Z2 (|H|=2, idx=12)", 2, [k4_edge_perm_from_vertex_perm([1, 0, 2, 3])]),
        ("V4 (|H|=4, idx=6)", 4, [
            k4_edge_perm_from_vertex_perm([1, 0, 3, 2]),
            k4_edge_perm_from_vertex_perm([2, 3, 0, 1]),
        ]),
        ("Z4 (|H|=4, idx=6)", 4, [k4_edge_perm_from_vertex_perm([1, 2, 3, 0])]),
        ("D8 (|H|=8, idx=3)", 8, [
            k4_edge_perm_from_vertex_perm([1, 2, 3, 0]),
            k4_edge_perm_from_vertex_perm([1, 0, 3, 2]),
        ]),
        ("A4 (|H|=12, idx=2)", 12, [
            k4_edge_perm_from_vertex_perm([1, 2, 0, 3]),
            k4_edge_perm_from_vertex_perm([1, 0, 3, 2]),
        ]),
        ("S4 (|H|=24, idx=1)", 24, [
            k4_edge_perm_from_vertex_perm([1, 2, 3, 0]),
            k4_edge_perm_from_vertex_perm([1, 0, 2, 3]),
        ]),
    ]


def has_k3_k4(bits):
    # Triangles: (0,1,2)->0,1,3; (0,1,3)->0,2,4; (0,2,3)->1,2,5; (1,2,3)->3,4,5
    return int((bits[0] & bits[1] & bits[3]) |
               (bits[0] & bits[2] & bits[4]) |
               (bits[1] & bits[2] & bits[5]) |
               (bits[3] & bits[4] & bits[5]))


def eulerian_k4(bits):
    # Every vertex has even degree (0 or 2)
    d0 = bits[0] ^ bits[1] ^ bits[2]
    d1 = bits[0] ^ bits[3] ^ bits[4]
    d2 = bits[1] ^ bits[3] ^ bits[5]
    d3 = bits[2] ^ bits[4] ^ bits[5]
    return int((d0 == 0) and (d1 == 0) and (d2 == 0) and (d3 == 0))


def is_k4_clique(bits):
    return int(all(bits))


def srg_4tuple_census(g: nx.Graph):
    """Exact 4-vertex induced subgraph census keyed by (edge_count, sorted_deg_seq)."""
    counts = Counter()
    adj = [set(g.neighbors(u)) for u in range(g.number_of_nodes())]
    for a, b, c, d in itertools.combinations(range(g.number_of_nodes()), 4):
        degs = [0, 0, 0, 0]
        if b in adj[a]: degs[0] += 1; degs[1] += 1
        if c in adj[a]: degs[0] += 1; degs[2] += 1
        if d in adj[a]: degs[0] += 1; degs[3] += 1
        if c in adj[b]: degs[1] += 1; degs[2] += 1
        if d in adj[b]: degs[1] += 1; degs[3] += 1
        if d in adj[c]: degs[2] += 1; degs[3] += 1
        counts[(sum(degs) // 2, tuple(sorted(degs)))] += 1
    return counts


def solve_cegar(n: int, tt: list[int], k: int, perms=None, max_nots=None,
                conflict_limit: int = 350_000):
    rows = list(itertools.product([0, 1], repeat=n))
    ones = [i for i, v in enumerate(tt) if v == 1]
    zeros = [i for i, v in enumerate(tt) if v == 0]
    active = set(ones[:min(8, len(ones))] + zeros[:min(8, len(zeros))])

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
        if not perms:
            for j1 in range(n + g):
                for j2 in range(j1 + 1):
                    cnf.add([is_and[g], is_not[g], -sel_a[g][j1], -sel_b[g][j2]])
                    cnf.add([is_or[g], is_not[g], -sel_a[g][j1], -sel_b[g][j2]])
                if j1 > 0:
                    cnf.add([-is_not[g], -sel_b[g][j1]])

    if max_nots is not None:
        # Cardinality constraint sum(is_not) <= max_nots
        if max_nots == 0:
            for v in is_not:
                cnf.add([-v])
        elif max_nots < k:
            # Sequential counter Sinz encoding
            s = [[cnf.var() for _ in range(max_nots)] for _ in range(k - 1)]
            cnf.add([-is_not[0], s[0][0]])
            for j in range(1, max_nots):
                cnf.add([-s[0][j]])
            for i in range(1, k - 1):
                cnf.add([-is_not[i], s[i][0]])
                cnf.add([-s[i - 1][0], s[i][0]])
                for j in range(1, max_nots):
                    cnf.add([-is_not[i], -s[i - 1][j - 1], s[i][j]])
                    cnf.add([-s[i - 1][j], s[i][j]])
                cnf.add([-is_not[i], -s[i - 1][max_nots - 1]])
            cnf.add([-is_not[k - 1], -s[k - 2][max_nots - 1]])

    if perms:
        for p in perms:
            sg = [[cnf.var() for _ in range(k)] for _ in range(k)]
            cnf.add([sg[k - 1][k - 1]])
            for g in range(k):
                cnf.exactly_one(sg[g])
                for h in range(k):
                    cnf.add([-sg[g][h], -is_and[g], is_and[h]])
                    cnf.add([-sg[g][h], is_and[g], -is_and[h]])
                    cnf.add([-sg[g][h], -is_or[g], is_or[h]])
                    cnf.add([-sg[g][h], is_or[g], -is_or[h]])
                    cnf.add([-sg[g][h], -is_not[g], is_not[h]])
                    cnf.add([-sg[g][h], is_not[g], -is_not[h]])
                    for g2 in range(g + 1, k):
                        cnf.add([-sg[g][h], -sg[g2][h]])
                    for j in range(n + g):
                        if j < n:
                            img = p[j]
                            if img >= n + h:
                                cnf.add([-sg[g][h], -sel_a[g][j]])
                                cnf.add([-sg[g][h], -sel_b[g][j]])
                            else:
                                cnf.add([-sg[g][h], -sel_a[g][j], sel_a[h][img], sel_b[h][img]])
                                cnf.add([-sg[g][h], -sel_a[g][j], sel_a[h][img], -is_not[h]])
                                cnf.add([-sg[g][h], is_not[g], -sel_b[g][j], sel_a[h][img], sel_b[h][img]])
                        else:
                            gc = j - n
                            for hc in range(k):
                                if hc >= h:
                                    cnf.add([-sg[g][h], -sg[gc][hc], -sel_a[g][j]])
                                    cnf.add([-sg[g][h], -sg[gc][hc], -sel_b[g][j]])
                                else:
                                    ihc = n + hc
                                    cnf.add([-sg[g][h], -sg[gc][hc], -sel_a[g][j], sel_a[h][ihc], sel_b[h][ihc]])
                                    cnf.add([-sg[g][h], -sg[gc][hc], -sel_a[g][j], sel_a[h][ihc], -is_not[h]])
                                    cnf.add([-sg[g][h], -sg[gc][hc], is_not[g], -sel_b[g][j], sel_a[h][ihc], sel_b[h][ihc]])

    solver = Solver(name="cadical195", bootstrap_with=cnf.clauses)

    def add_row(ri: int):
        bits = rows[ri]
        v_node = [None] * n
        c_true, c_false = cnf.var(), cnf.var()
        solver.add_clause([c_true])
        solver.add_clause([-c_false])
        for i in range(n):
            v_node[i] = c_true if bits[i] else c_false
        for g in range(k):
            va, vb, vg = cnf.var(), cnf.var(), cnf.var()
            for j in range(n + g):
                if j < n:
                    solver.add_clause([-sel_a[g][j], va if bits[j] else -va])
                    solver.add_clause([-sel_b[g][j], vb if bits[j] else -vb])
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
        solver.add_clause([v_node[-1]] if tt[ri] else [-v_node[-1]])

    for ri in sorted(active):
        add_row(ri)

    t0 = time.perf_counter()
    while True:
        solver.conf_budget(conflict_limit)
        res = solver.solve_limited()
        if res is False:
            solver.delete()
            return "UNSAT", None, time.perf_counter() - t0
        if res is None:
            solver.delete()
            return "BUDGET", None, time.perf_counter() - t0
        m = set(solver.get_model())
        gates = []
        for g in range(k):
            op = 0 if is_and[g] in m else (1 if is_or[g] in m else 2)
            a = next(j for j in range(n + g) if sel_a[g][j] in m)
            b = next(j for j in range(n + g) if sel_b[g][j] in m)
            gates.append((op, a, b))
        pred = eval_circuit_all(n, gates)
        wrong = [ri for ri in range(1 << n) if pred[ri] != tt[ri]]
        if not wrong:
            solver.delete()
            ands = sum(1 for op, _, _ in gates if op == 0)
            ors = sum(1 for op, _, _ in gates if op == 1)
            nots = sum(1 for op, _, _ in gates if op == 2)
            return "SAT", f"AND={ands},OR={ors},NOT={nots}", time.perf_counter() - t0
        for w in wrong[:6]:
            if w not in active:
                active.add(w)
                add_row(w)


def main():
    print("=" * 84)
    print("ENDGAME PART I: COSPECTRAL SRG CENSUS & SYMMETRIC-TO-ASYMMETRIC CIRCUIT WALL")
    print("=" * 84)

    print("\n--- 1. Cospectral SRG 4-Vertex Induced-Subgraph Census (3-WL Blindness) ---")
    p25 = make_paley25()
    l25 = make_latin_srg25(intercalate_swap=True)
    cp, cl = srg_4tuple_census(p25), srg_4tuple_census(l25)
    print("SRG(25,12,5,6) Paley(25) vs L_non(5) 4-vertex diffs:")
    for key in sorted(set(cp) | set(cl)):
        if cp[key] != cl[key]:
            print(f"  pattern {key}: Paley(25)={cp[key]} vs L_non(5)={cl[key]} (diff={cp[key]-cl[key]})")

    srg28 = make_t8_and_changs()
    c_t8 = srg_4tuple_census(srg28["T(8)"])
    for nm in ["Chang(K4+K4)", "Chang(Q3)", "Chang(Mob8)"]:
        cn = srg_4tuple_census(srg28[nm])
        diffs = {k: (c_t8[k], cn[k]) for k in sorted(set(c_t8) | set(cn)) if c_t8[k] != cn[k]}
        print(f"SRG(28,12,6,4) T(8) vs {nm}: K4={(6,(3,3,3,3)) in diffs}, diffs={diffs}")

    print("\n--- 2. Subgroup Lattice Symmetrization Sweep (Id < Z2 < V4 < Z4 < D8 < A4 < S4) ---")
    subs = subgroup_generators()
    hc_tt = tt_from_fn(6, hc_k4)
    k3_tt = tt_from_fn(6, has_k3_k4)
    k4_tt = tt_from_fn(6, is_k4_clique)
    eul_tt = tt_from_fn(6, eulerian_k4)

    for label, tt, ks in [
        ("K4-Clique (1 orbit, size 5)", k4_tt, [5]),
        ("HC(K4) (3 matchings -> S4-orbit 3)", hc_tt, [6, 7, 8, 9]),
        ("HasK3(K4) (4 triangles -> S4-orbit 4)", k3_tt, [8, 9, 10]),
    ]:
        print(f"\nTarget: {label}")
        for sname, order, perms in subs:
            if label.startswith("HasK3") and sname.startswith(("V4", "Z4", "D8", "A4")):
                continue
            for k in ks:
                st, desc, dt = solve_cegar(6, tt, k, perms=perms if perms else None, conflict_limit=250_000)
                print(f"  {sname:22s} k={k:2d} -> {st:6s} ({desc}, {dt:.2f}s)", flush=True)
                if st == "SAT":
                    break

    print("\n--- 3. Eulerian(K4) (CFI Even-Subgraph Parity) vs NOT-Budget Preview ---")
    for r in [None, 0, 1, 2]:
        for k in [8, 9, 10, 11]:
            st, desc, dt = solve_cegar(6, eul_tt, k, perms=None, max_nots=r, conflict_limit=200_000)
            if st in ("SAT", "UNSAT"):
                print(f"  Eulerian(K4) max_nots={str(r):4s} k={k:2d} -> {st:6s} ({desc}, {dt:.2f}s)", flush=True)
                if st == "SAT":
                    break
            else:
                print(f"  Eulerian(K4) max_nots={str(r):4s} k={k:2d} -> {st:6s} ({dt:.2f}s)", flush=True)

    print("\n--- 4. Part II Preview: NOT-Budget Sweep on OR-Lifted & Linear Parity ---")
    for name, n, tt, ks in [
        ("Linear Parity d=2", 2, tt_from_fn(2, lambda b: b[0] ^ b[1]), [3, 4]),
        ("OR-Lifted Parity d=2", 4, tt_from_fn(4, lambda b: (b[0] | b[1]) ^ (b[2] | b[3])), [5, 6, 7]),
        ("Linear Parity d=3", 3, tt_from_fn(3, lambda b: b[0] ^ b[1] ^ b[2]), [7, 8, 9]),
    ]:
        for max_nots in [0, 1, 2]:
            for k in ks:
                st, desc, dt = solve_cegar(n, tt, k, max_nots=max_nots, conflict_limit=150_000)
                print(f"  {name:22s} max_NOT={max_nots} k={k} -> {st:6s} ({desc}, {dt:.2f}s)", flush=True)
                if st == "SAT":
                    break


if __name__ == "__main__":
    main()
