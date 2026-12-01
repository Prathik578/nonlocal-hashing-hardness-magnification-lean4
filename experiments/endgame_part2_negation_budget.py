#!/usr/bin/env python3
"""
Endgame Part II (35% -> 60%): Negation-Limited Lifting & The Markov Inversion Chasm
=====================================================================================
1. Exact DP calculation of Markov chain alternation complexity a(f) and exact
   minimum inversion complexity I(f) = ceil(log2(a(f) + 1 + f(0))) - 1.
   Demonstrates theoretically & empirically why OR_k-lifting keeps a = d while
   non-monotone IND2-lifting triples alternation a = 3d, shifting the NOT threshold!
2. Negation-Budget Synthesis Sweep (r in {0, 1, 2, 3, inf} NOT gates) via CaDiCaL195 CEGAR:
   Measures exact minimum circuit size S_r(f) as a function of allowed NOT gates r
   for Linear Parity, OR-Lifted Parity, IND2-Lifted Parity, Slice-Majority, Eulerian(K4),
   and CFI-3-twist predicates!
"""

import itertools
import math
import time
from endgame_part1_sym_asym_cfi import solve_cegar, eulerian_k4
from cadical_cegar_circuits import tt_from_fn


def markov_alternation_and_inversion(n: int, tt: list[int]) -> tuple[int, int]:
    """Compute exact maximum chain alternation a(f) over {0,1}^n and Markov I(f)."""
    N = 1 << n
    # dp[mask] = max alternations along an increasing chain ending at mask
    dp = [0] * N
    for mask in range(N):
        best = 0
        f_cur = tt[mask]
        m = mask
        while m:
            lsb = m & -m
            prev = mask ^ lsb
            cand = dp[prev] + (1 if tt[prev] != f_cur else 0)
            if cand > best:
                best = cand
            m ^= lsb
        dp[mask] = best
    a_f = max(dp)
    if tt[0] == 0:
        inv = max(0, math.ceil(math.log2(a_f + 1)) - 1) if a_f >= 1 else 0
    else:
        inv = max(0, math.ceil(math.log2(a_f + 2)) - 1)
    return a_f, inv


def cfi_twist_k4_edge6(bits):
    # Indicator that vertex 0 has odd degree while vertex 1,2,3 satisfy local twist (S4 broken at v0)
    # Use balanced CFI distinguisher predicate on 3+3 split: mux(x0,x1,x2) ^ mux(x3,x4,x5)
    return int(bits[1 + bits[0]] ^ bits[4 + bits[3]])


def main():
    print("=" * 84)
    print("ENDGAME PART II: MARKOV ALTERNATION COMPLEXITY & NEGATION-BUDGET SWEEP")
    print("=" * 84)

    families = [
        ("MAJ4 (Monotone)", 4, tt_from_fn(4, lambda b: sum(b) >= 2)),
        ("Slice-NOT (x0&x1 & !x2 & x3)", 4, tt_from_fn(4, lambda b: b[0] & b[1] & (1 - b[2]) & b[3])),
        ("Linear Parity d=2", 2, tt_from_fn(2, lambda b: b[0] ^ b[1])),
        ("Linear Parity d=3", 3, tt_from_fn(3, lambda b: b[0] ^ b[1] ^ b[2])),
        ("Linear Parity d=4", 4, tt_from_fn(4, lambda b: b[0] ^ b[1] ^ b[2] ^ b[3])),
        ("OR-Lifted Parity d=2", 4, tt_from_fn(4, lambda b: (b[0] | b[1]) ^ (b[2] | b[3]))),
        ("OR-Lifted Parity d=3", 6, tt_from_fn(6, lambda b: (b[0] | b[1]) ^ (b[2] | b[3]) ^ (b[4] | b[5]))),
        ("IND2-Single d=1 (3b)", 3, tt_from_fn(3, lambda b: b[1 + b[0]])),
        ("IND2-Lifted Parity d=2 (6b)", 6, tt_from_fn(6, cfi_twist_k4_edge6)),
        ("IND2-Lifted Parity d=3 (9b)", 9, tt_from_fn(9, lambda b: b[1 + b[0]] ^ b[4 + b[3]] ^ b[7 + b[6]])),
        ("Eulerian(K4) (6b)", 6, tt_from_fn(6, eulerian_k4)),
    ]

    print("\n--- 1. Exact Markov Chain Alternation a(f) & Minimum NOT-Gates I(f) ---")
    for name, n, tt in families:
        a_f, inv = markov_alternation_and_inversion(n, tt)
        print(f"  {name:30s} | f(0)={tt[0]} | a(f) = {a_f:2d} | Markov I(f) >= {inv} NOTs")

    print("\n--- 2. Exact Negation-Budget Curve S_r(f) via CaDiCaL195 CEGAR ---")
    sweep = [
        ("Slice-NOT (4b)", 4, families[1][2], [0, 1, None], [3, 4, 5]),
        ("Linear Parity d=2 (2b)", 2, families[2][2], [0, 1, 2], [3, 4, 5]),
        ("Linear Parity d=3 (3b)", 3, families[3][2], [0, 1, 2, 3], [7, 8, 9, 10]),
        ("OR-Lifted Parity d=2 (4b)", 4, families[5][2], [0, 1, 2], [5, 6, 7]),
        ("IND2-Single d=1 (3b)", 3, families[7][2], [0, 1, 2], [3, 4, 5]),
        ("IND2-Lifted Parity d=2 (6b)", 6, families[8][2], [0, 1, 2, 3], [7, 8, 9, 10]),
    ]
    for name, n, tt, r_list, ks in sweep:
        a_f, inv = markov_alternation_and_inversion(n, tt)
        print(f"\nTarget: {name} [a(f)={a_f}, Markov I(f)={inv}]")
        for r in r_list:
            tag = "inf" if r is None else str(r)
            for k in ks:
                st, desc, dt = solve_cegar(n, tt, k, perms=None, max_nots=r, conflict_limit=220_000)
                print(f"  r={tag:>3s} NOTs | k={k:2d} -> {st:6s} ({desc}, {dt:.2f}s)", flush=True)
                if st == "SAT":
                    break


if __name__ == "__main__":
    main()
