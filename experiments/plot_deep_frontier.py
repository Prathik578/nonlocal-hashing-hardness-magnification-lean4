#!/usr/bin/env python3
"""Generate Deep Frontier (Angles 1-3 Unrestricted P/poly Attack) publication figure."""

from pathlib import Path
import matplotlib.pyplot as plt
import numpy as np

fig, (ax1, ax2, ax3) = plt.subplots(1, 3, figsize=(17.2, 5.4), dpi=180)

# Panel (a): Angle 3 CaDiCaL195 Exact & UNSAT Lower Bounds (Unrestricted {AND, OR, NOT})
labels_a = [
    "OR2-Par\nd=2 (4b)",
    "HC(K4)\n(6b)",
    "K4-2M+2OR\n(8b)",
    "IND2^x3\n(4b)",
    "IND2&IND2\n(6b)",
    "IND2-Par\nd=2 (6b)",
    "OR2-Tseitin\nC3 (6b)",
    "IND2^(x3..7)\n(8b)",
    "OR2-Par\nd=5 (10b)",
    "OR2-K4-Ts\nValid (12b)",
]
vals_a = [6, 7, 7, 8, 9, 9, 9, 10, 9, 9]
is_exact = [True, True, True, True, True, False, False, False, False, False]
colors_a = ["#0284c7" if e else "#dc2626" for e in is_exact]
bars_a = ax1.bar(range(len(labels_a)), vals_a, color=colors_a, width=0.62)
ax1.set_xticks(range(len(labels_a)))
ax1.set_xticklabels(labels_a, rotation=32, ha="right", fontsize=7.4)
ax1.set_ylim(0, 12.0)
ax1.set_ylabel("Unrestricted {AND, OR, NOT} Gates")
ax1.set_title("Angle 3: CaDiCaL195 Optimal Circuits & LBs\n(Blue = Exact s*, Red = Proven UNSAT LB)", fontsize=9.8, fontweight="bold")
ax1.grid(True, axis="y", linestyle="--", alpha=0.35)
ann_a = ["s*=6", "s*=7", "s*=7", "s*=8\n(bi=1)", "s*=9\n(bi=2)", ">=9", ">=9", ">=10", ">=9", ">=9"]
for rect, txt in zip(bars_a, ann_a):
    ax1.text(rect.get_x() + rect.get_width()/2, rect.get_height() + 0.18, txt, ha="center", va="bottom", fontsize=7.0)

# Panel (b): Angle 1 Permutation-Invariant Balanced Cut Diversity (min vs max log2 rows)
labels_b = [
    "OR2-Par\nd=2 (4b)",
    "IND2^x3\n(4b)",
    "HC(K4)\n(6b)",
    "IND2-Par\nd=2 (6b)",
    "OR2-Ts\nC3 (6b)",
    "IND2x2+OR2\n(8b)",
    "OR2-Par\nd=5 (10b)",
    "K4-IND2\nCFI (12b)",
    "IND2-Par\nd=4 (12b)",
    "OR2-K4-Ts\nValid (12b)",
]
min_div = [1.00, 1.58, 2.00, 1.00, 2.00, 2.00, 2.00, 1.00, 1.00, 2.32]
max_div = [1.00, 2.00, 3.00, 3.00, 3.00, 4.00, 5.00, 5.61, 5.00, 6.00]
xb = np.arange(len(labels_b))
ax2.vlines(xb, min_div, max_div, color="#475569", linewidth=2.2, alpha=0.75)
ax2.scatter(xb, min_div, color="#059669", s=46, zorder=3, label="Min Balanced Cut log2(rows) [Adv. Perm Inv]")
ax2.scatter(xb, max_div, color="#7c3aed", s=46, marker="^", zorder=3, label="Max Balanced Cut log2(rows)")
ax2.set_xticks(xb)
ax2.set_xticklabels(labels_b, rotation=32, ha="right", fontsize=7.4)
ax2.set_ylim(0, 6.8)
ax2.set_ylabel("log2(Distinct Truth-Table Rows)")
ax2.set_title("Angle 1: Permutation & NOT-Invariant Cut Bottleneck\n(rowDiversity <= 2^|leftCutIds|)", fontsize=9.8, fontweight="bold")
ax2.grid(True, axis="y", linestyle="--", alpha=0.35)
ax2.legend(fontsize=7.3, loc="upper left")

# Panel (c): Angle 2 Sparsity & Atserias-Muller Magnification Scaling
vs = [6, 10, 25, 28, 64, 128]
dense_ts = [0.667, 0.800, 0.920, 0.929, 0.969, 0.984]
iso_edge = [0.633, 0.484, 0.279, 0.259, 0.147, 0.088]
iso_cubed = [0.0439, 0.0218, 0.0054, 0.0045, 0.0011, 0.0003]
ax3.plot(vs, dense_ts, "o--", color="#dc2626", linewidth=2.0, label="Dense Tseitin SAT (non-sparse!)")
ax3.plot(vs, iso_edge, "s-", color="#d97706", linewidth=2.0, label="CFI ISO-Orbit v! (N = v(v-1)/2)")
ax3.plot(vs, iso_cubed, "^-", color="#059669", linewidth=2.2, label="Padded CFI Orbit (N = v^3 -> 2^{o(N)})")
ax3.set_xscale("log", base=2)
ax3.set_xticks(vs)
ax3.set_xticklabels([str(v) for v in vs], fontsize=8.2)
ax3.set_ylim(-0.04, 1.08)
ax3.set_xlabel("Base Graph Vertices v (log2 scale)")
ax3.set_ylabel("Sparsity Ratio log2(|Q|) / N")
ax3.set_title("Angle 2: Sparsity Threshold for Magnification\n(Raw Tseitin Fails; Padded CFI-Orbit Qualifies)", fontsize=9.8, fontweight="bold")
ax3.grid(True, linestyle="--", alpha=0.35)
ax3.legend(fontsize=7.5, loc="center right")

plt.tight_layout()
out_paths = [
    Path("/home/prathik/p_vs_np_lab/experiments/deep_frontier_unrestricted.png"),
    Path("/home/prathik/Obsidian/P_vs_NP_Lab/05_Daily_Logs/deep_frontier_unrestricted.png"),
]
for p in out_paths:
    p.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(p, bbox_inches="tight")
print("SAVED_PLOTS:", [str(p) for p in out_paths])
