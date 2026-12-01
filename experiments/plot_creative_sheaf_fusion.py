#!/usr/bin/env python3
"""Generate publication-grade 3-panel summary figure for Day 7 Bridge 1 + Bridge 2 audit."""

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def main():
    fig, axes = plt.subplots(1, 3, figsize=(16.5, 5.2), dpi=180)
    plt.rcParams.update({"font.size": 9.5})

    # Panel 1: Sheaf Cohomology H^1 across benchmarks (Raw vs Affine-Quotient)
    ax = axes[0]
    labels = ["Const 0", "Parity6", "HC(K4)", "OR2-C3", "IND2-Par6", "Rand-6a"]
    raw_deriv = [0, 45, 7, 36, 35, 0]
    raw_not = [8, 45, 43, 36, 35, 0]
    aff_zero = [0, 0, 12, 0, 0, 0]
    x = np.arange(len(labels))
    w = 0.26
    ax.bar(x - w, raw_deriv, w, label="Raw F₂ Deriv H¹(f)", color="#3b82f6")
    ax.bar(x, raw_not, w, label="Raw F₂ Deriv H¹(¬f)", color="#ef4444", alpha=0.85)
    ax.bar(x + w, aff_zero, w, label="Aff-Quot H¹(f)=H¹(¬f)", color="#10b981")
    ax.set_xticks(x)
    ax.set_xticklabels(labels, rotation=22, ha="right")
    ax.set_ylabel("dim H¹ (Z₂ Balanced-Cut Complex)")
    ax.set_title("Bridge 1 Audit: Parity, NOT & Rand Collapse")
    ax.legend(fontsize=8)
    ax.grid(axis="y", alpha=0.3)

    # Panel 2: Single-AND Gate Subadditivity Failure (n=6)
    ax = axes[1]
    ops = ["lin g1", "lin g2", "g1 & g2\n(1 AND)", "IND2 h1", "IND2 h2", "h1 & h2\n(1 AND)"]
    c0_aff = [0, 0, 18, 7, 7, 50]
    h1_aff = [0, 0, 10, 0, 0, 1]
    h1_der = [0, 0, 54, 12, 12, 66]
    x2 = np.arange(len(ops))
    ax.bar(x2 - w, c0_aff, w, label="Aff-Quot C⁰", color="#6366f1")
    ax.bar(x2, h1_aff, w, label="Aff-Zero H¹", color="#f59e0b")
    ax.bar(x2 + w, h1_der, w, label="Aff-Deriv H¹", color="#ec4899")
    ax.set_xticks(x2)
    ax.set_xticklabels(ops, fontsize=8.5)
    ax.set_ylabel("Stalk / Cohomology Dimension")
    ax.set_title("Formal No-Go: Single AND Gate Spike")
    ax.annotate("0+0 → 10 / 54\n(Subadditivity fails!)", xy=(2, 54), xytext=(2.1, 58),
                arrowprops=dict(arrowstyle="->", color="#be185d"), fontsize=8, fontweight="bold", color="#be185d")
    ax.legend(fontsize=8)
    ax.grid(axis="y", alpha=0.3)

    # Panel 3: Bridge 2 MCSP[sigma] Sparsity Decay (Evading Natural Proofs)
    ax = axes[2]
    ells = np.array([8, 12, 16, 20, 24])
    N_vals = 2 ** ells
    dens_sqrt = [0.218681, 0.024718, 0.002468, 0.000227, 0.000021]
    dens_cube = [0.184695, 0.037324, 0.006816, 0.001264, 0.000229]
    ax.semilogy(ells, dens_sqrt, "o-", linewidth=2, color="#0ea5e9", label="MCSP[2^{√ℓ}] log₂|YES|/N")
    ax.semilogy(ells, dens_cube, "s--", linewidth=2, color="#14b8a6", label="MCSP[2^{ℓ/3}] log₂|YES|/N")
    ax.set_xlabel("Truth-Table Input Bits ℓ (N = 2^ℓ)")
    ax.set_ylabel("log₂|YES| / N (Log Scale)")
    ax.set_title("Bridge 2: 2^{o(N)} MCSP Sparsity (vs Largeness)")
    ax.grid(True, which="both", alpha=0.3)
    ax.legend(fontsize=8)
    for i, l in enumerate(ells):
        if l in (8, 16, 24):
            ax.annotate(f"{dens_sqrt[i]:.1e}", (l, dens_sqrt[i]), textcoords="offset points",
                        xytext=(0, -14), ha="center", fontsize=7.5, color="#0369a1")

    fig.suptitle("Day 7: Bridge 1 (Cut-Poset Sheaf) Self-Repair + Bridge 2 (MCSP Sparsity & Magnification)",
                 fontsize=12, fontweight="bold")
    plt.tight_layout()
    out1 = "/home/prathik/p_vs_np_lab/experiments/bridge1_2_sheaf_mcsp_fusion.png"
    out2 = "/home/prathik/Obsidian/P_vs_NP_Lab/05_Daily_Logs/bridge1_2_sheaf_mcsp_fusion.png"
    plt.savefig(out1, dpi=180)
    plt.savefig(out2, dpi=180)
    print(f"Saved plots to:\n  {out1}\n  {out2}")


if __name__ == "__main__":
    main()
