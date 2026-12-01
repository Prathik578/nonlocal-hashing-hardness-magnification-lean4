#!/usr/bin/env python3
"""
Generates a 3-panel verified empirical audit figure `frontier_strike_audit.png`
from our exact Mechanism A, B, and C referee experiments:
  Panel 1: Non-Local Linear-Size O(N) RA-Expander Hash (GenGates/N vs min_wt/N vs N)
  Panel 2: Full-NO vs Two-Sided Sparse Hash Slack |NO|*b vs |K| (m vs |NO|)
  Panel 3: Mechanism C Non-Linear Invariants on n=6 (F2-Rank NOT stability vs 1-Fooling collapse)
"""

import math
import random
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

from frontier_strike_deep_probe import build_ra_expander_hash_matrix, gf2_rank, truth_table_matrix
from frontier_strike_mechanisms_referee import fooling_set_lower_bound


def main():
    # --- Panel 1 data: RA-expander hash across N ---
    Ns = [32, 64, 128, 256]
    gate_ratios = []
    min_wt_ratios = []
    for N in Ns:
        m = max(12, int(2 * (math.log2(N) ** 1.2)))
        m = min(m, N // 2)
        min_w_best = N
        max_g = 0
        for k in range(16):
            # 5*N + 1 accumulator + 4*m taps model OR exact build_ra_expander_hash_matrix
            _, gen_g, min_w, _, _ = build_ra_expander_hash_matrix(N, m, seed=2000 + k)
            min_w_best = min(min_w_best, min_w)
            max_g = max(max_g, gen_g)
        gate_ratios.append(max_g / N)
        min_wt_ratios.append(min_w_best / N)

    # --- Panel 2 data: max |NO|*b / |K| for Full-NO (N=10, |YES|=4, |NO|=1020) vs Sparse-NO (|NO|=16) ---
    N2 = 10
    K2 = 64
    rng = random.Random(7)
    all_vecs = [tuple((x >> i) & 1 for i in range(N2)) for x in range(1 << N2)]
    yes_sub = np.array(all_vecs[:4], dtype=np.uint8)
    no_full = np.array(all_vecs[4:], dtype=np.uint8)
    no_sparse = np.array(all_vecs[4:20], dtype=np.uint8)
    ms = [4, 6, 8, 9, 10]
    slack_full = []
    slack_sparse = []
    for m in ms:
        c_full = np.zeros(len(no_full), dtype=int)
        c_sp = np.zeros(len(no_sparse), dtype=int)
        for k in range(K2):
            M = np.array([[rng.randint(0, 1) for _ in range(m)] for _ in range(N2)], dtype=np.uint8)
            y_imgs = {tuple(((yes_sub @ M) % 2)[i].tolist()) for i in range(len(yes_sub))}
            for idx, r in enumerate((no_full @ M) % 2):
                if tuple(r.tolist()) in y_imgs:
                    c_full[idx] += 1
            for idx, r in enumerate((no_sparse @ M) % 2):
                if tuple(r.tolist()) in y_imgs:
                    c_sp[idx] += 1
        slack_full.append((len(no_full) * int(c_full.max())) / K2)
        slack_sparse.append((len(no_sparse) * int(c_sp.max())) / K2)

    # --- Panel 3 data: F2-Rank vs 1-Fooling on n=6 (balanced cut (0,1,2) | (3,4,5)) ---
    A, B = (0, 1, 2), (3, 4, 5)
    fns = {
        "Parity_6": lambda x: x[0] ^ x[1] ^ x[2] ^ x[3] ^ x[4] ^ x[5],
        "g1 & g2": lambda x: (x[0] ^ x[1] ^ x[2]) & (x[3] ^ x[4] ^ x[5]),
        "!(g1 & g2)": lambda x: 1 ^ ((x[0] ^ x[1] ^ x[2]) & (x[3] ^ x[4] ^ x[5])),
        "Eq_3": lambda x: int(x[0] == x[3] and x[1] == x[4] and x[2] == x[5]),
        "NEQ_3": lambda x: 1 ^ int(x[0] == x[3] and x[1] == x[4] and x[2] == x[5]),
        "HC(K4)": lambda x: int(
            (x[0] and x[3] and x[5] and x[2])
            or (x[0] and x[4] and x[5] and x[1])
            or (x[1] and x[3] and x[4] and x[2])
        ),
    }
    labels = list(fns.keys())
    ranks = [gf2_rank(truth_table_matrix(f, A, B, 6)) for f in fns.values()]
    fools = [fooling_set_lower_bound(truth_table_matrix(f, A, B, 6)) for f in fns.values()]

    fig, axes = plt.subplots(1, 3, figsize=(15, 4.5))

    # Plot 1
    ax = axes[0]
    x_pos = np.arange(len(Ns))
    ax.bar(x_pos - 0.18, gate_ratios, width=0.35, label="s_hash / N (GenGates)", color="#1f77b4")
    ax.bar(x_pos + 0.18, [r * 10 for r in min_wt_ratios], width=0.35, label="10 * (min_wt / N)", color="#ff7f0e")
    ax.set_xticks(x_pos)
    ax.set_xticklabels([str(n) for n in Ns])
    ax.set_xlabel("Input size N")
    ax.set_title("Mech A: O(N) Hash vs Omega(N) Non-Locality")
    ax.axhline(2.5, color="#ff7f0e", ls="--", lw=1, label="min_wt >= 0.25*N threshold")
    ax.legend(fontsize=8)
    ax.grid(alpha=0.25)

    # Plot 2
    ax = axes[1]
    ax.semilogy(ms, slack_full, "o-", label="Full |NO|=1020", color="#d62728")
    ax.semilogy(ms, [max(0.05, s) for s in slack_sparse], "s-", label="Sparse |NO|=16", color="#2ca02c")
    ax.axhline(1.0, color="black", ls="--", lw=1.2, label="hSlack threshold (|NO|*b/|K| < 1)")
    ax.set_xlabel("Hash output bits m (N=10)")
    ax.set_ylabel("|NO| * b_max / |K| (log scale)")
    ax.set_title("Mech B: Two-Sided Sparsity Capacity Wall")
    ax.legend(fontsize=8)
    ax.grid(alpha=0.25)

    # Plot 3
    ax = axes[2]
    xp = np.arange(len(labels))
    ax.bar(xp - 0.18, ranks, width=0.35, label="GF(2)-Rank (NOT shift <= 1)", color="#9467bd")
    ax.bar(xp + 0.18, fools, width=0.35, label="1-Fooling Set (collapses on !Eq)", color="#8c564b")
    ax.set_xticks(xp)
    ax.set_xticklabels(labels, rotation=25, ha="right", fontsize=8)
    ax.set_ylabel("Invariant value on 8x8 cut")
    ax.set_title("Mech C: NOT Stability vs Rectangle Collapse")
    ax.legend(fontsize=8)
    ax.grid(alpha=0.25)

    plt.tight_layout()
    out_path = "/home/prathik/p_vs_np_lab/experiments/frontier_strike_audit.png"
    plt.savefig(out_path, dpi=150)
    print(f"Saved plot to {out_path}")
    print("Panel 1 gate_ratios:", [round(v, 2) for v in gate_ratios], "min_wt_ratios:", [round(v, 2) for v in min_wt_ratios])
    print("Panel 2 slack_full:", [round(v, 2) for v in slack_full], "slack_sparse:", [round(v, 2) for v in slack_sparse])
    print("Panel 3 labels:", labels, "ranks:", ranks, "fools:", fools)


if __name__ == "__main__":
    main()
