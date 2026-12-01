#!/usr/bin/env python3
"""Focused Angle 3 follow-up: test whether unrestricted {AND, OR, NOT} DAGs can
compress across IND2 / OR2 boundaries below naive compositional gate counts."""

from deep_frontier_anti_cancellation_lab import (
    analyze_dag_topology,
    cegar_optimal_dag,
    format_gates,
    tt_int_from_fn,
)


def main():
    ind2 = lambda s, y0, y1: y1 if s else y0
    probes = [
        ("IND2(3b) & IND2(3b) (6b)", 6,
         lambda b: ind2(b[0], b[1], b[2]) & ind2(b[3], b[4], b[5]), 7, 10, 15.0),
        ("IND2-Par d=2 (6b) k>=9", 6,
         lambda b: ind2(b[0], b[1], b[2]) ^ ind2(b[3], b[4], b[5]), 9, 12, 20.0),
        ("OR2-Par d=3 (6b) k>=9", 6,
         lambda b: (b[0] | b[1]) ^ (b[2] | b[3]) ^ (b[4] | b[5]), 9, 11, 18.0),
        ("IND2 & (x3^x4^x5) (6b)", 6,
         lambda b: ind2(b[0], b[1], b[2]) & (b[3] ^ b[4] ^ b[5]), 8, 12, 16.0),
        ("IND2 ^ (x3&x4&x5&x6&x7) (8b)", 8,
         lambda b: ind2(b[0], b[1], b[2]) ^ (b[3] & b[4] & b[5] & b[6] & b[7]), 10, 13, 18.0),
    ]
    print("=" * 90)
    print("ANGLE 3 EXACT ANTI-CANCELLATION COMPRESSION CHECK")
    print("=" * 90)
    for name, n, fn, sk, mk, tout in probes:
        tt_int = tt_int_from_fn(n, fn)
        status, gates, val, stats = cegar_optimal_dag(
            n, tt_int, max_gates=mk, per_k_timeout=tout, start_k=sk
        )
        if status == "EXACT":
            topo = analyze_dag_topology(n, gates)
            print(f"{name:30s} | EXACT s*={val} | AND={topo['ands']} OR={topo['ors']} "
                  f"NOT={topo['nots']} notD={topo['not_depth']} shFO2={topo['shared_gates_fo2']} "
                  f"bipolar={topo['bipolar_wires']} | {stats['time']:.2f}s")
            print(f"    DAG: {format_gates(n, gates)}")
        else:
            print(f"{name:30s} | LB >= {val} (stopped@{stats.get('stopped_at_k')}, {stats['time']:.2f}s)")


if __name__ == "__main__":
    main()
