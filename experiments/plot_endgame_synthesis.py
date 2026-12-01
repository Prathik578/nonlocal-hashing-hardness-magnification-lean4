#!/usr/bin/env python3
"""Generate Endgame Parts I-III publication figure for paper & Obsidian."""

from pathlib import Path
import matplotlib.pyplot as plt
import numpy as np

fig, (ax1, ax2, ax3) = plt.subplots(1, 3, figsize=(16.8, 5.2), dpi=180)

# Panel 1: Part I Subgroup Lattice Jump on HC(K4)
subgroups = ["Id\n(|H|=1)", "Z2\n(|H|=2)", "V4\n(|H|=4)", "Z4\n(|H|=4)", "D8\n(|H|=8)", "A4\n(|H|=12)", "S4\n(|H|=24)"]
hc_gates = [7, 7, 7, 7, 7, 9, 9]
c1 = ["#2563eb"]*5 + ["#dc2626", "#991b1b"]
b1 = ax1.bar(range(len(subgroups)), hc_gates, color=c1, width=0.58)
ax1.axhline(7.0, color="#64748b", linestyle=":", linewidth=1.2)
ax1.set_xticks(range(len(subgroups)))
ax1.set_xticklabels(subgroups, fontsize=8.0)
ax1.set_ylim(0, 11.2)
ax1.set_ylabel("Min {AND, OR, NOT} Circuit Size")
ax1.set_title("Part I: HC(K4) Stabilizer Threshold\n(Orbit 2 in D8 -> Orbit 3 in A4/S4)", fontsize=10.0, fontweight="bold")
ax1.grid(True, axis="y", linestyle="--", alpha=0.35)
labels1 = ["7", "7", "7", "7", "7", ">=9\n(k=8 UNSAT)", ">=9\n(k=8 UNSAT)"]
for rect, lbl in zip(b1, labels1):
    ax1.text(rect.get_x() + rect.get_width()/2, rect.get_height() + 0.22, lbl, ha="center", va="bottom", fontsize=7.2)

# Panel 2: Part II Markov Alternation & NOT-Budget Shift (OR vs IND2 vs Linear)
fams2 = ["Slice-NOT\n(4b)", "LinPar\nd=2", "LinPar\nd=3", "OR-Par\nd=2", "IND2-1\n(3b)", "IND2-Par\nd=2 (6b)", "Eulerian\n(K4)", "IND2-Par\nd=3 (9b)"]
alt_a = [2, 2, 3, 2, 3, 6, 3, 9]
inv_i = [1, 1, 1, 1, 1, 2, 2, 3]
x2 = np.arange(len(fams2))
w2 = 0.36
ba = ax2.bar(x2 - w2/2, alt_a, width=w2, color="#0284c7", label="Exact Chain Alternation a(f)")
bi = ax2.bar(x2 + w2/2, inv_i, width=w2, color="#d97706", label="Min NOT Gates I(f) (Markov)")
ax2.set_xticks(x2)
ax2.set_xticklabels(fams2, rotation=22, ha="right", fontsize=7.6)
ax2.set_ylim(0, 10.6)
ax2.set_ylabel("Alternations / Minimum NOTs")
ax2.set_title("Part II: Non-Monotone IND2 Triples a(f)\n(+1 NOT Shift vs OR-Lifting)", fontsize=10.0, fontweight="bold")
ax2.grid(True, axis="y", linestyle="--", alpha=0.35)
ax2.legend(fontsize=7.8, loc="upper left")
for r_a, v_a in zip(ba, alt_a):
    ax2.text(r_a.get_x() + r_a.get_width()/2, v_a + 0.15, str(v_a), ha="center", va="bottom", fontsize=7.4)
for r_i, v_i in zip(bi, inv_i):
    ax2.text(r_i.get_x() + r_i.get_width()/2, v_i + 0.15, str(v_i), ha="center", va="bottom", fontsize=7.4)

# Panel 3: Part III Bipartite Evaluation Rank over R vs GF(2) (mod x_i^2 - x_i)
fams3 = ["Det_3x3\n(mod 2)", "Perm_3x3\n>= 1", "Perm_3x3\nmod 3!=0", "HC(K5)\n(5|5)", "IND2-Par\nd=3", "Perm_2x2\n(IND2,OR)"]
rk_r  = [12, 12, 13, 18, 8, 16]
rk_f2 = [ 5, 12, 13, 18, 4,  7]
x3 = np.arange(len(fams3))
w3 = 0.36
br = ax3.bar(x3 - w3/2, rk_r, width=w3, color="#2563eb", label="Eval Matrix Rank over R")
bf = ax3.bar(x3 + w3/2, rk_f2, width=w3, color="#16a34a", label="Eval Matrix Rank over GF(2)")
ax3.set_xticks(x3)
ax3.set_xticklabels(fams3, rotation=20, ha="right", fontsize=7.8)
ax3.set_ylim(0, 21.0)
ax3.set_ylabel("Bipartite Matrix Rank rk(M_{X|Y})")
ax3.set_title("Part III: Booleanized Rank Mod x^2-x\n(Det3 Collapses mod 2; HC5/Perm Hold)", fontsize=10.0, fontweight="bold")
ax3.grid(True, axis="y", linestyle="--", alpha=0.35)
ax3.legend(fontsize=7.8, loc="upper left")
for rect, v in zip(br, rk_r):
    ax3.text(rect.get_x() + rect.get_width()/2, v + 0.25, str(v), ha="center", va="bottom", fontsize=7.5)
for rect, v in zip(bf, rk_f2):
    ax3.text(rect.get_x() + rect.get_width()/2, v + 0.25, str(v), ha="center", va="bottom", fontsize=7.5)

fig.tight_layout()
outs = [
    Path("/home/prathik/p_vs_np_lab/experiments/endgame_parts1_2_3.png"),
    Path("/home/prathik/Obsidian/P_vs_NP_Lab/05_Daily_Logs/endgame_parts1_2_3.png"),
    Path("/home/prathik/p_vs_np_lab/paper/figures/endgame_parts1_2_3.png"),
]
for p in outs:
    p.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(p)
print("Saved Endgame synthesis plot to all targets.")
