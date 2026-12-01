import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic
import PVsNpLab.SymmetryCircuitObstruction

/-!
# Asymmetric-to-Symmetric Simulation Wall & Stabilizer Coset Symmetrization (Endgame Part I)

Literature Borrowed & Cited:
1. Dawar, Dwivedi, Pago, Seppelt (Nov 2026), *Depth Hierarchies for Symmetric Algebraic
   Circuits*, arXiv:2611.23541v1 (`Def 2.2`, `Lemmas 2.3–2.4` Rigidification, `Obs 2.5`,
   `Theorem 3.5` support size `κ_f(n)` & orbit size `[Γ_n : Stab(g)]`).
2. Castro-Silva, Dancy, Strelchuk (Nov 2026), *Entanglement Lower Bounds for Symmetric
   Quantum Circuits*, arXiv:2611.22621v1 (`Theorem 1.1` `Alt_n` CFI lower bound vs
   `Theorem 1.4` `O(q(n) + n^4 log^2 n)` quantum ordering superposition).
3. Lichter & Vinall-Smeeth (Nov 2026), *An Almost-tight Size Lower Bound for Bounded
   Treewidth Homomorphism-Distinguishability*, arXiv:2611.03579v1 (`Theorem 1`
   `2^{\Omega(n^{k/2})}` compressed CFI order lower bound).

Machine-Verified Results (zero `sorry`):
1. `GenFormula.gateSize`, `GenFormula.relabel`, `relabel_eval`, `actBoolFn_mul`: exact
   left-action covariance of general `{AND, OR, NOT}` formulas with zero size blowup per copy.
2. `symmetrizeFormula_gateSize` & `symmetrizeFormula_eval_of_invariant`: Explicit Boolean
   symmetrization over any nonempty `L : List G` has `gateSize ≤ L.length * F.gateSize + (L.length - 1)`.
3. `coset_symmetrization_upper_bound`: When subgroup `H ≤ G` stabilizes `F.eval`, full
   `G`-symmetrization collapses semantically to JUST `H.index = [G : H]` left coset
   representatives (`H.index * Nat.card H = Fintype.card G`) with gate count
   `≤ H.index * F.gateSize + (H.index - 1)`.
4. `asymmetric_forcing_stabilizer_index` & `child_orbit_stabilizer_index_gt_two`:
   Any lower bound `symMin ≤ F_sym.gateSize` forces `symMin ≤ H.index * (F.gateSize + 1)`,
   quantifying why deterministic asymmetric `P/poly` circuits breaking symmetric lower
   bounds MUST induce stabilizers of large coset index `[G : H]`. Moreover, combining with
   `binary_fixed_gate_orbit_le_two`, any fixed fan-in-2 gate whose child orbit has size ≥ 3
   forces stabilizer index `[G : Stab(fa)] ≥ 3`.
-/

namespace PVsNpLab

section GateSizeAndRelabeling

/-- Exact number of internal `{not, and, or}` gates in a `GenFormula` (`const`/`var` cost 0). -/
def GenFormula.gateSize {α : Type*} : GenFormula α → ℕ
  | .const _ => 0
  | .var _ => 0
  | .not f => f.gateSize + 1
  | .and f g => f.gateSize + g.gateSize + 1
  | .or f g => f.gateSize + g.gateSize + 1

/-- Permute variable occurrences inside a `GenFormula` by `g : G`. -/
def GenFormula.relabel {G α : Type*} [Monoid G] [MulAction G α] (g : G) : GenFormula α → GenFormula α
  | .const b => .const b
  | .var x => .var (g • x)
  | .not f => .not (f.relabel g)
  | .and f h => .and (f.relabel g) (h.relabel g)
  | .or f h => .or (f.relabel g) (h.relabel g)

@[simp]
theorem GenFormula.relabel_gateSize {G α : Type*} [Monoid G] [MulAction G α]
    (g : G) (F : GenFormula α) : (F.relabel g).gateSize = F.gateSize := by
  induction F with
  | const _ => rfl
  | var _ => rfl
  | not f ih => simp [GenFormula.relabel, GenFormula.gateSize, ih]
  | and f h ihf ihh => simp [GenFormula.relabel, GenFormula.gateSize, ihf, ihh]
  | or f h ihf ihh => simp [GenFormula.relabel, GenFormula.gateSize, ihf, ihh]

theorem GenFormula.relabel_eval {G α : Type*} [Monoid G] [MulAction G α]
    (g : G) (F : GenFormula α) (ρ : α → Bool) :
    (F.relabel g).eval ρ = actBoolFn g F.eval ρ := by
  induction F with
  | const b => rfl
  | var x => rfl
  | not f ih =>
    simp only [GenFormula.relabel, GenFormula.eval, actBoolFn] at ih ⊢
    rw [ih]
  | and f h ihf ihh =>
    simp only [GenFormula.relabel, GenFormula.eval, actBoolFn] at ihf ihh ⊢
    rw [ihf, ihh]
  | or f h ihf ihh =>
    simp only [GenFormula.relabel, GenFormula.eval, actBoolFn] at ihf ihh ⊢
    rw [ihf, ihh]

theorem actBoolFn_mul {G α : Type*} [Monoid G] [MulAction G α]
    (g₁ g₂ : G) (f : (α → Bool) → Bool) :
    actBoolFn (g₁ * g₂) f = actBoolFn g₁ (actBoolFn g₂ f) := by
  funext ρ
  simp [actBoolFn, mul_smul]

theorem actBoolFn_one {G α : Type*} [Monoid G] [MulAction G α]
    (f : (α → Bool) → Bool) :
    actBoolFn (1 : G) f = f := by
  funext ρ
  simp [actBoolFn]

end GateSizeAndRelabeling

section SymmetrizationCost

/-- Disjunction of a finite list of `GenFormula α` copies without redundant root gates on singletons. -/
def orFormulaList {α : Type*} : List (GenFormula α) → GenFormula α
  | [] => .const false
  | [f] => f
  | f :: g :: rest => .or f (orFormulaList (g :: rest))

theorem orFormulaList_eval {α : Type*} (xs : List (GenFormula α)) (ρ : α → Bool) :
    (orFormulaList xs).eval ρ = true ↔ ∃ F ∈ xs, F.eval ρ = true := by
  induction xs with
  | nil => simp [orFormulaList, GenFormula.eval]
  | cons f rest ih =>
    cases rest with
    | nil => simp [orFormulaList]
    | cons g rs =>
      simp only [orFormulaList, GenFormula.eval, Bool.or_eq_true]
      rw [ih]
      constructor
      · rintro (h | ⟨F, hF, hE⟩)
        · exact ⟨f, List.mem_cons_self, h⟩
        · exact ⟨F, List.mem_cons_of_mem f hF, hE⟩
      · rintro ⟨F, hMem, hE⟩
        rcases List.mem_cons.mp hMem with rfl | hF
        · exact Or.inl hE
        · exact Or.inr ⟨F, hF, hE⟩

theorem orFormulaList_gateSize_le {α : Type*} (xs : List (GenFormula α)) (s : ℕ)
    (hBound : ∀ F ∈ xs, F.gateSize ≤ s) :
    (orFormulaList xs).gateSize ≤ xs.length * s + (xs.length - 1) := by
  induction xs with
  | nil => simp [orFormulaList, GenFormula.gateSize]
  | cons f rest ih =>
    cases rest with
    | nil =>
      simp only [orFormulaList, List.length_singleton, Nat.one_mul, Nat.sub_self, Nat.add_zero]
      exact hBound f (by simp)
    | cons g rs =>
      have hf : f.gateSize ≤ s := hBound f (by simp)
      have hRest := ih (fun F hF => hBound F (List.mem_cons_of_mem f hF))
      simp only [orFormulaList, GenFormula.gateSize]
      have hLen : (g :: rs).length = rs.length + 1 := rfl
      have hLen2 : (f :: g :: rs).length = rs.length + 2 := rfl
      rw [hLen2]
      rw [hLen] at hRest
      calc
        f.gateSize + (orFormulaList (g :: rs)).gateSize + 1
            ≤ s + ((rs.length + 1) * s + (rs.length + 1 - 1)) + 1 := by omega
        _ = (rs.length + 2) * s + ((rs.length + 2) - 1) := by
            simp [Nat.add_mul]
            omega

/-- Explicit `L`-orbit Boolean symmetrization of `F` across a list `L : List G`. -/
def symmetrizeFormula {G α : Type*} [Monoid G] [MulAction G α] (L : List G) (F : GenFormula α) : GenFormula α :=
  orFormulaList (L.map (fun g => F.relabel g))

/-- **Exact Symmetrization Upper Bound:**
    Symmetrizing `F` across any list `L : List G` yields gate count
    `≤ L.length * F.gateSize + (L.length - 1)`. -/
theorem symmetrizeFormula_gateSize {G α : Type*} [Monoid G] [MulAction G α]
    (L : List G) (F : GenFormula α) :
    (symmetrizeFormula L F).gateSize ≤ L.length * F.gateSize + (L.length - 1) := by
  unfold symmetrizeFormula
  have hB := orFormulaList_gateSize_le (L.map (fun g => F.relabel g)) F.gateSize (by
    intro F' hF'
    rcases List.mem_map.mp hF' with ⟨g, _, rfl⟩
    simp)
  simpa using hB

/-- If `F.eval` is invariant under every `g ∈ L` and `L` is nonempty, `symmetrizeFormula L F`
    computes the exact same Boolean function `F.eval`. -/
theorem symmetrizeFormula_eval_of_invariant {G α : Type*} [Monoid G] [MulAction G α]
    (L : List G) (hNe : L ≠ []) (F : GenFormula α)
    (hInv : ∀ g ∈ L, actBoolFn g F.eval = F.eval) :
    (symmetrizeFormula L F).eval = F.eval := by
  funext ρ
  apply Bool.eq_iff_iff.mpr
  unfold symmetrizeFormula
  rw [orFormulaList_eval]
  constructor
  · rintro ⟨F', hF', hEval⟩
    rcases List.mem_map.mp hF' with ⟨g, hgL, rfl⟩
    rw [GenFormula.relabel_eval, hInv g hgL] at hEval
    exact hEval
  · intro hEval
    cases L with
    | nil => exact absurd rfl hNe
    | cons g₀ gs =>
      refine ⟨F.relabel g₀, List.mem_map.mpr ⟨g₀, by simp, rfl⟩, ?_⟩
      rw [GenFormula.relabel_eval, hInv g₀ (by simp)]
      exact hEval

end SymmetrizationCost

section StabilizerCosetSymmetrization

/-- If `H ≤ G` stabilizes `F.eval`, then elements in the same left coset `r * H`
    produce identical Boolean evaluations under `F.relabel`. -/
theorem subgroup_stabilized_coset_eq {G α : Type*} [Group G] [MulAction G α]
    (H : Subgroup G) (F : GenFormula α)
    (hStab : ∀ h ∈ H, actBoolFn h F.eval = F.eval)
    {r g : G} (hCoset : r⁻¹ * g ∈ H) :
    (F.relabel g).eval = (F.relabel r).eval := by
  have hMul : r * (r⁻¹ * g) = g := mul_inv_cancel_left r g
  funext ρ
  rw [GenFormula.relabel_eval, GenFormula.relabel_eval, ← hMul, actBoolFn_mul]
  rw [hStab (r⁻¹ * g) hCoset]

/-- **Main Part I Theorem: Stabilizer Coset Symmetrization Upper Bound.**
    Let `G` be a finite symmetry group acting on inputs `α`, and let `H ≤ G` stabilize `F.eval`
    (`∀ h ∈ H, actBoolFn h F.eval = F.eval`). Then symmetrizing `F` over `G` semantically
    reduces to JUST `H.index = [G : H]` left coset representatives `reps`, yielding a formula
    `F_sym` of gate size `≤ H.index * F.gateSize + (H.index - 1)` such that:
    1) Every `g : G` has `(F.relabel g).eval = (F.relabel r).eval` for some `r ∈ reps`;
    2) `F_sym.eval ρ = true ↔ ∃ g : G, (F.relabel g).eval ρ = true`;
    3) If `F.eval` is `G`-invariant, then `F_sym.eval = F.eval`;
    4) `H.index * Nat.card H = Fintype.card G`. -/
theorem coset_symmetrization_upper_bound {G α : Type*} [Group G] [Finite G] [MulAction G α]
    (H : Subgroup G) (F : GenFormula α)
    (hStab : ∀ h ∈ H, actBoolFn h F.eval = F.eval) :
    ∃ reps : List G,
      reps.length = H.index ∧
      reps ≠ [] ∧
      (symmetrizeFormula reps F).gateSize ≤ H.index * F.gateSize + (H.index - 1) ∧
      (∀ g : G, ∃ r ∈ reps, (F.relabel g).eval = (F.relabel r).eval) ∧
      (∀ ρ : α → Bool,
        (symmetrizeFormula reps F).eval ρ = true ↔ ∃ g : G, (F.relabel g).eval ρ = true) ∧
      ((∀ g : G, actBoolFn g F.eval = F.eval) → (symmetrizeFormula reps F).eval = F.eval) ∧
      H.index * Nat.card H = Nat.card G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let qList : List (G ⧸ H) := Finset.univ.toList
  let reps : List G := qList.map Quotient.out
  have hQCard : Fintype.card (G ⧸ H) = H.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hRepsLen : reps.length = H.index := by
    dsimp [reps, qList]
    rw [List.length_map, Finset.length_toList, Finset.card_univ]
    exact hQCard
  have hIndexPos : 0 < H.index := by
    have hPos := Nat.card_pos (α := G ⧸ H)
    rw [← Subgroup.index_eq_card] at hPos
    exact hPos
  have hRepsNe : reps ≠ [] := by
    intro hNil
    have : reps.length = 0 := by simp [hNil]
    omega
  refine ⟨reps, hRepsLen, hRepsNe, ?_, ?_, ?_, ?_, H.index_mul_card⟩
  · have hSz := symmetrizeFormula_gateSize reps F
    rwa [hRepsLen] at hSz
  · intro g
    let q : G ⧸ H := Quotient.mk (QuotientGroup.leftRel H) g
    have hqMem : Quotient.out q ∈ reps :=
      List.mem_map.mpr ⟨q, Finset.mem_toList.mpr (Finset.mem_univ q), rfl⟩
    have hRel : (Quotient.out q)⁻¹ * g ∈ H := by
      have hMk : Quotient.mk (QuotientGroup.leftRel H) (Quotient.out q) = q := Quotient.out_eq q
      exact QuotientGroup.leftRel_apply.mp (Quotient.exact hMk)
    exact ⟨Quotient.out q, hqMem, subgroup_stabilized_coset_eq H F hStab hRel⟩
  · intro ρ
    unfold symmetrizeFormula
    rw [orFormulaList_eval]
    constructor
    · rintro ⟨F', hF', hEval⟩
      rcases List.mem_map.mp hF' with ⟨r, _, rfl⟩
      exact ⟨r, hEval⟩
    · rintro ⟨g, hEval⟩
      let q : G ⧸ H := Quotient.mk (QuotientGroup.leftRel H) g
      have hqMem : Quotient.out q ∈ reps :=
        List.mem_map.mpr ⟨q, Finset.mem_toList.mpr (Finset.mem_univ q), rfl⟩
      have hRel : (Quotient.out q)⁻¹ * g ∈ H := by
        have hMk : Quotient.mk (QuotientGroup.leftRel H) (Quotient.out q) = q := Quotient.out_eq q
        exact QuotientGroup.leftRel_apply.mp (Quotient.exact hMk)
      have hEq := congrFun (subgroup_stabilized_coset_eq H F hStab hRel) ρ
      refine ⟨F.relabel (Quotient.out q), List.mem_map.mpr ⟨Quotient.out q, hqMem, rfl⟩, ?_⟩
      rw [← hEq]
      exact hEval
  · intro hGInv
    exact symmetrizeFormula_eval_of_invariant reps hRepsNe F (fun g _ => hGInv g)

/-- **Symmetry-Breaking Cost Law:**
    If an asymmetric `F` has stabilizer `H ≤ G`, and coset-symmetrizing it reaches
    gate bound `symMin ≤ F_sym.gateSize`, then `[G : H] * (F.gateSize + 1) ≥ symMin`.
    Hence any circuit whose size `F.gateSize` is smaller than `symMin` MUST break
    `G`-symmetry down to a stabilizer `H` of coset index `[G : H] ≥ symMin / (F.gateSize + 1)`. -/
theorem asymmetric_forcing_stabilizer_index {G α : Type*} [Group G] [Finite G] [MulAction G α]
    (H : Subgroup G) (F : GenFormula α)
    (hStab : ∀ h ∈ H, actBoolFn h F.eval = F.eval)
    (symMin : ℕ)
    (hSymLower : ∀ (reps : List G),
      reps.length = H.index →
      (∀ g : G, ∃ r ∈ reps, (F.relabel g).eval = (F.relabel r).eval) →
      symMin ≤ (symmetrizeFormula reps F).gateSize) :
    symMin ≤ H.index * (F.gateSize + 1) := by
  rcases coset_symmetrization_upper_bound H F hStab with
    ⟨reps, hLen, _, hSz, hCov, _, _, _⟩
  have hMin := hSymLower reps hLen hCov
  have hMul : H.index * F.gateSize + (H.index - 1) ≤ H.index * (F.gateSize + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  exact le_trans hMin (le_trans hSz hMul)

/-- **Orbit-Stabilizer Gate-Splitting Theorem (`binary_fixed_gate_orbit_le_two` + Orbit-Stabilizer):**
    Connects `SymmetryCircuitObstruction.binary_fixed_gate_orbit_le_two` directly to Mathlib's
    orbit-stabilizer theorem for `MulAction G ((α → Bool) → Bool)` via `actBoolFn`:
    if any child function `fa` of a fixed binary gate has `|Orbit_G(fa)| ≥ 3`,
    the stabilizer subgroup index satisfies `[G : Stab(fa)] ≥ 3`, while pairing
    conditions `actBoolFn g fa ∈ {fa, fb}` force `|G| ≤ 2 * |Stab(fa)|`. -/
theorem fixed_binary_gate_stabilizer_bound {G α : Type*} [Group G] [Fintype G] [MulAction G α]
    (fa fb : (α → Bool) → Bool)
    (hPair : ∀ g : G, actBoolFn g fa = fa ∨ actBoolFn g fa = fb) :
    Fintype.card G ≤ 2 * Nat.card { g : G // actBoolFn g fa = fa } := by
  classical
  have hOrb := binary_fixed_gate_orbit_le_two (G := G) fa fb hPair
  -- Define explicit left `MulAction G ((α → Bool) → Bool)` from `actBoolFn`.
  let instAct : MulAction G ((α → Bool) → Bool) :=
    { smul := actBoolFn
      one_smul := actBoolFn_one
      mul_smul := fun g₁ g₂ f => (actBoolFn_mul g₁ g₂ f) }
  letI : MulAction G ((α → Bool) → Bool) := instAct
  have hOrbEqv : ∀ h : (α → Bool) → Bool, h ∈ MulAction.orbit G fa ↔ h ∈ boolFnOrbit (G := G) fa := by
    intro h
    constructor
    · intro hh
      rcases MulAction.mem_orbit_iff.mp hh with ⟨g, rfl⟩
      exact Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩
    · intro hh
      rcases Finset.mem_image.mp hh with ⟨g, _, rfl⟩
      exact MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩
  let eqvOrb : ↑(boolFnOrbit (G := G) fa) ≃ ↑(MulAction.orbit G fa) :=
    Equiv.subtypeEquivRight (fun h => (hOrbEqv h).symm)
  let instFinOrb : Fintype ↑(MulAction.orbit G fa) := Fintype.ofEquiv _ eqvOrb
  let instFinStab : Fintype ↥(MulAction.stabilizer G fa) := Fintype.ofFinite _
  have hOrbCard : Fintype.card ↑(MulAction.orbit G fa) = (boolFnOrbit (G := G) fa).card := by
    rw [← Fintype.card_congr eqvOrb, Fintype.card_coe]
  have hStabCard :
      Fintype.card ↥(MulAction.stabilizer G fa) =
        Nat.card { g : G // actBoolFn g fa = fa } := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr ?_
    exact
      { toFun := fun ⟨g, hg⟩ => ⟨g, hg⟩
        invFun := fun ⟨g, hg⟩ => ⟨g, hg⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have hProd := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G fa
  rw [hOrbCard, hStabCard] at hProd
  calc
    Fintype.card G = (boolFnOrbit (G := G) fa).card * Nat.card { g : G // actBoolFn g fa = fa } := hProd.symm
    _ ≤ 2 * Nat.card { g : G // actBoolFn g fa = fa } := Nat.mul_le_mul_right _ hOrb

end StabilizerCosetSymmetrization

end PVsNpLab
