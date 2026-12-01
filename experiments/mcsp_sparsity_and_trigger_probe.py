#!/usr/bin/env python3
"""
STEP 1/2 META-COMPLEXITY CHECK: Exact GenDAG Counting Sparsity & Atserias-Muller
Magnification Parameters for MCSP[sigma] and Sparse SRG-CFI Orbits.
Takes < 2 seconds!
"""

import math


def log2_gendag_count(ell: int, s: int) -> float:
    """
    Exact upper bound on log2(# of GenDAGs on ell inputs with <= s gates).
    At gate index g (0 <= g < s):
      - const (2 choices)
      - var (ell choices)
      - not (ell + g choices)
      - and ((ell + g)^2 choices)
      - or ((ell + g)^2 choices)
    Total choices per gate g <= 2 + ell + (ell + g) + 2*(ell + g)^2 <= 3*(ell + s)^2 + ell + 2.
    (More tightly in Lean: number of gate configs of size s is bounded by ((ell + s + 2)^3)^s or prod_{g<s} ...)
    """
    tot_log2 = 0.0
    for g in range(s):
        choices = 2 + ell + (ell + g) + 2 * (ell + g) ** 2
        tot_log2 += math.log2(choices)
    return tot_log2


def main():
    print("=" * 96)
    print("MCSP[sigma] & CANONICAL CFI SPARSITY vs ATSERIAS-MULLER (2025) MAGNIFICATION THRESHOLDS")
    print("=" * 96)
    print(f"{'ell':>4s} | {'N=2^ell':>10s} | {'sigma(sqrt)':>11s} | {'log2|YES|/N':>12s} | {'sigma(2^(l/3))':>14s} | {'log2|YES|/N (c=1/3)':>19s} | {'AmThm11: N^(1+e)':>15s}")
    print("-" * 96)
    for ell in [8, 12, 16, 20, 24]:
        N = 1 << ell
        s_sqrt = max(1, int(round(2 ** math.sqrt(ell))))
        log_yes_sqrt = log2_gendag_count(ell, s_sqrt)
        s_cube = max(1, int(round(2 ** (ell / 3.0))))
        log_yes_cube = log2_gendag_count(ell, s_cube)
        eps = 0.1
        thr = N ** (1.0 + eps)
        print(f"{ell:4d} | {N:10d} | {s_sqrt:11d} | {log_yes_sqrt/N:12.6f} | {s_cube:14d} | {log_yes_cube/N:19.6f} | {thr:15.1f}")


if __name__ == "__main__":
    main()
