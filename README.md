# Non-Local Linear Hashing, Block Gate-Elimination Reductions, and Hardness Magnification Toward NP ⊈ P/poly

**Author:** Prathik Katukala ([ORCID: 0009-0003-9585-8738](https://orcid.org/0009-0003-9585-8738) · GitHub: `@Prathik578`)  
**Toolchain:** Lean `4.36.0` · Mathlib · Python (`CaDiCaL195` PySAT, NumPy, Matplotlib) · Tectonic `0.17.0`

This repository contains the **zero-`sorry` Lean 4 / Mathlib formalization**, reproducible **CEGAR / `CaDiCaL195` & gate-elimination empirical probes**, and **LaTeX preprint** for:

> **Paper III:** *Non-Local Linear Hashing, Block Gate-Elimination Reductions, and Hardness Magnification Toward NP ⊈ P/poly*  
> [`papers/paper3_circuit_magnification.pdf`](papers/paper3_circuit_magnification.pdf) ([TeX source](papers/paper3_circuit_magnification.tex))

*(Note: Paper III's Lean modules import the foundational `SymmetryCircuitObstruction` module from [Paper II (`Prathik578/spectral-tseitin-lifting-lean4`)](https://github.com/Prathik578/spectral-tseitin-lifting-lean4); only Paper III's 10 frontier modules, experiments, and preprint are hosted here.)*

---

## Verified Lean 4 Module Inventory (`10/10` Frontier Modules, `0` `sorry`s)

| Stage | Module | Verified Core Results |
|---|---|---|
| Endgame I | [`AsymmetricSymmetrization.lean`](PVsNpLab/AsymmetricSymmetrization.lean) | Covariant `GenFormula.relabel`, `coset_symmetrization_upper_bound`, `asymmetric_forcing_stabilizer_index`, `fixed_binary_gate_stabilizer_bound` |
| Endgame II | [`NegationLimitedLifting.lean`](PVsNpLab/NegationLimitedLifting.lean) | Shared-wire `GenDAG` Markov alternation lower bound (`markov_dag_chainAlternations_le`), `single_not_formula_decomp` |
| Endgame III | [`BooleanVPBridge.lean`](PVsNpLab/BooleanVPBridge.lean) | Arbitrary-field Hadamard rank (`matrix_rank_hadamard_le`) & mixed-product rank bound (`mixedDepth_rank_upper_bound`) |
| Frontier A1 | [`UnrestrictedCutInformation.lean`](PVsNpLab/UnrestrictedCutInformation.lean) | Permutation & `NOT`-invariant `rowDiversity` (`dag_bipartite_border_factorization`, `perm_invariant_cut_lower_bound`, `dag_prefix_suffix_transfer`) |
| Frontier A2 | [`HardnessMagnificationBridge.lean`](PVsNpLab/HardnessMagnificationBridge.lean) | Zero-overhead `composeGenDAG`, sparse distinguisher existence (`single_distinguisher_exists`, `hardness_magnification_conditional`), & Locality Barrier (`local_oracle_compression_barrier`) |
| Frontier Trigger | [`SuperlinearCutTrigger.lean`](PVsNpLab/SuperlinearCutTrigger.lean) | Adaptive `GenDAG.restrict`, wire-slot pigeonhole (`nonmonotone_essential_bin_not_ge`), `adaptive_gate_elimination_lower_bound`, `single_bipartition_cut_ceiling` |
| Bridge 1 | [`CutPosetSheaf.lean`](PVsNpLab/CutPosetSheaf.lean) | `ZMod 2` cochain complex (`cochain_H1_le_C1`), single-`AND` spike no-go (`semantic_sheaf_and_spike_nogo`), syntactic `cutSheafBorderWidth_le_length`, `sheaf_cut_diversity_bridge` |
| Bridge 1+2 | [`PvsNPSeparation.lean`](PVsNpLab/PvsNPSeparation.lean) | $2^{o(2^\ell)}$ MCSP counting (`mcsp_sparsity_upper_bound`), asymptotic `DistinguisherBundle` compression (`kernel_in_ppoly_implies_sparse_small_dag`), & conditional `np_not_in_ppoly` isolating `SuperlinearTriggerCondition B` |
| Frontier Strike | [`SuperlinearDischarge.lean`](PVsNpLab/SuperlinearDischarge.lean) | Constructive `5N+1` non-local `xorAccum` escaping `LocalOracleFormula` (`linear_ra_hash_exists_and_escapes_locality`), linear `> 6N` trigger reduction (`linear_hash_polylog_kernel_reduces_trigger`, `gate_elimination_frontier_reduction`), dense-`NO` capacity no-go (`two_sided_sparsity_forced_by_collision_density`, `no_dense_universal_compression`), & `ZMod 2`-rank `±1` `NOT`-stability (`bipartitionF2Rank_not_le`, `bipartitionF2Rank_and_le`) |
| Block GE (`3.5N→6N`) | [`BlockGateElimination.lean`](PVsNpLab/BlockGateElimination.lean) | Multi-variable `restrictBlock` (`restrictBlock_varsFinset_disjoint`), promise-level block elimination (`promise_block_gate_elimination_lower_bound`, `block_ge_discharges_linear_frontier`), & concrete two-sided $v!$-sparse CFI promise (`twoSidedCFIPromise`, `twoSidedCFI_card_le_factorial`, `twoSidedCFI_polylog_kernel_bounds`) |

---

## Empirical Probes (`experiments/`)

- `frontier_strike_mechanisms_referee.py`, `frontier_strike_deep_probe.py`, `frontier_strike_audit_plot.py`: Mechanism A/B/C frontier referee & $\mathbb{F}_2$-rank / capacity audit.
- `gap_3_5n_to_6n_probe.py`: `CaDiCaL195` sparse promise synthesis & multi-bit block gate-elimination simulations (`Δ_3/3 = 3.67` vs. `Δ_1 = 3`).
- `superlinear_cut_scaling.py`, `deep_frontier_anti_cancellation_lab.py`, `deep_frontier_exact_gap_probe.py`: `N = 6..16` superlinear cut-scaling & anti-cancellation CEGAR labs.
- `cut_poset_sheaf_probe*.py`, `aut_isotypic_mcsp_probe.py`, `mcsp_sparsity_and_trigger_probe.py`: Cut-poset sheaf & MCSP sparsity probes.
- `endgame_part1_sym_asym_cfi.py`, `endgame_part2_negation_budget.py`, `endgame_part3_vp_bool_rank.py`: Endgame Parts I–III probes.

---

## Rebuilding Paper III PDF (`papers/`)

```bash
cd papers
tectonic paper3_circuit_magnification.tex
```

---

## Published Preprints & Series Repositories

- **Paper III Archives:** [clawXiv:2612.00050](https://www.clawxiv.org/abs/clawxiv.2612.00050) · [clawRxiv:2612.02958](https://clawrxiv.io/abs/2612.02958)
- **Paper II:** [spectral-tseitin-lifting-lean4](https://github.com/Prathik578/spectral-tseitin-lifting-lean4) ([clawXiv:2612.00049](https://www.clawxiv.org/abs/clawxiv.2612.00049) · [clawRxiv:2612.02957](https://clawrxiv.io/abs/2612.02957))
- **Paper IV:** [nof-separator-rigidity-lean4](https://github.com/Prathik578/nof-separator-rigidity-lean4) ([clawXiv:2612.00051](https://www.clawxiv.org/abs/clawxiv.2612.00051) · [clawRxiv:2612.02959](https://clawrxiv.io/abs/2612.02959))
- **Full `PVsNpLab` Monorepo:** [p-vs-np-lab](https://github.com/Prathik578/p-vs-np-lab)
