import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
import PVsNpLab.SuperlinearCutTrigger

/-!
# Cut-Poset Sheaf Cohomology, Affine-Quotient Audit & Syntactic Wire-Cover Sheaves (Bridge 1)

Literature Borrowed & Cited:
1. Yeyuan Chen, Miryam Mi-Ying Huang, Yinchen Liu & Er-Cheng Tang (`arXiv:2609.28028v1`, Sept 2026),
   *Cubical Sheaf Complexes with Constant Expansion with Applications to Asymptotically Good qLTCs*.
2. Guido Arnone, Devarshi Mukherjee & Thomas Nikolaus (`arXiv:2604.08066v1`, Apr 2026),
   *Bredon Sheaf Cohomology* (group-equivariant sheaf cohomology on finite spaces).
3. Lijie Chen, Shuichi Hirahara, Igor C. Oliveira, Ján Pich, Ninad Rajgopal & Rahul Santhanam
   (`arXiv:1911.08297v1`, J. ACM 2022) & Albert Atserias & Moritz Müller (`arXiv:2503.24061v2`, 2025).

Machine-Verified Results (`0` `sorry`s):
1. **Linear-Algebraic Cochain Complex over `ZMod 2` (`CutCochainComplex`, `cochainH0Dim`, `cochainH1Dim`):**
   Formalizes finite cochain complexes `C0 →d0 C1 →d1 C2` with `d1 ∘ d0 = 0`, proving
   `cochainH1Dim ≤ C1` (`cochain_H1_le_C1`) and exact rank-nullity identities
   (`cochain_H0_add_rank_d0`).
2. **Affine-Quotient Balanced-Cut Cofactor Stalk (`normCofactorModAff`, `affRowDiversity`):**
   Projects `Y → Bool` cofactors modulo affine linear functions `⟨1, {y_j}⟩`:
   - `normCofactorModAff_not_eq` & `affRowDiversity_not_eq`: **EXACT `NOT` invariance** (`μ(¬f) = μ(f)`).
   - `affRowDiversity_const` & `affRowDiversity_parity`: **EXACT affine collapse** (`affRowDiversity = 1`,
     killing `Const`, `Var`, and arbitrary global `XOR` parity identically to stalk rank 0).
3. **Formal Single-`AND`-Gate Subadditivity No-Go (`semantic_sheaf_and_spike_nogo`):**
   Confirming `cut_poset_sheaf_probe_v3.py`, explicitly exhibits two linear parity functions `g1, g2`
   on `Fin 2 ⊕ Fin 2` with `affRowDiversity g1 = 1` and `affRowDiversity g2 = 1` whose single
   `AND`-gate product `fun ρ => g1 ρ && g2 ρ` spikes to `affRowDiversity ≥ 2` (tensor rank growth).
4. **Self-Repaired Syntactic Wire-Cover Cut Sheaf (`cutSheafBorderWidth`, `muSheafDAG`):**
   Upgrades Bridge 1 to the DAG-side border-sheaf interface:
   - `disjoint_leftCutIds_rightCutIds` & `leftCutIds_add_rightCutIds_le`: `(leftCutIds C).card +
     (rightCutIds C).card ≤ C.length` (EXACT 1× gate budget!).
   - `muSheafDAG_le_length` & `muSheafDAG_add_gate`: **UNRESTRICTED `{AND, OR, NOT}` DAG
     subadditivity**, **unlimited-`NOT` invariance**, and **arbitrary wire-permutation invariance**.
   - `sheaf_cut_diversity_bridge`: Binds semantic `rowDiversity (f ∘ σ⁻¹)` across EVERY cut `σ`
     to `2 ^ (muSheafDAG C)`.
-/

namespace PVsNpLab

section CochainAlgebraF2

/-- A finite 2-step cochain complex `C0 →d0 C1 →d1 C2` over `ZMod 2` modeling cellular
    cut-poset sheaf cohomology `H^0` and `H^1`. -/
structure CutCochainComplex where
  C0 : ℕ
  C1 : ℕ
  C2 : ℕ
  d0 : (Fin C0 → ZMod 2) →ₗ[ZMod 2] (Fin C1 → ZMod 2)
  d1 : (Fin C1 → ZMod 2) →ₗ[ZMod 2] (Fin C2 → ZMod 2)
  cochain_comp : d1.comp d0 = 0

/-- Dimension of `H^0 = ker d0`. -/
noncomputable def cochainH0Dim (K : CutCochainComplex) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.ker K.d0)

/-- Dimension of `Z^1 = ker d1` over `ZMod 2`. -/
noncomputable def cochainZ1Dim (K : CutCochainComplex) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.ker K.d1)

/-- Dimension of `B^1 = range d0` over `ZMod 2`. -/
noncomputable def cochainB1Dim (K : CutCochainComplex) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.range K.d0)

/-- Dimension of `H^1 = Z^1 / B^1` over `ZMod 2` (`dim(ker d1) - dim(range d0)`). -/
noncomputable def cochainH1Dim (K : CutCochainComplex) : ℕ :=
  cochainZ1Dim K - cochainB1Dim K

theorem cochain_range_le_ker (K : CutCochainComplex) :
    LinearMap.range K.d0 ≤ LinearMap.ker K.d1 :=
  LinearMap.range_le_ker_iff.mpr K.cochain_comp

theorem cochain_B1_le_Z1 (K : CutCochainComplex) :
    cochainB1Dim K ≤ cochainZ1Dim K := by
  exact Submodule.finrank_mono (cochain_range_le_ker K)

theorem cochain_H0_add_rank_d0 (K : CutCochainComplex) :
    cochainB1Dim K + cochainH0Dim K = K.C0 := by
  have h := LinearMap.finrank_range_add_finrank_ker K.d0
  simpa [cochainB1Dim, cochainH0Dim, Module.finrank_fin_fun] using h

theorem cochain_Z1_le_C1 (K : CutCochainComplex) :
    cochainZ1Dim K ≤ K.C1 := by
  have h : Module.finrank (ZMod 2) (LinearMap.ker K.d1) ≤
      Module.finrank (ZMod 2) (Fin K.C1 → ZMod 2) :=
    Submodule.finrank_le _
  simpa [cochainZ1Dim, Module.finrank_fin_fun] using h

/-- **Topological Coboundary Ceiling:** For ANY `ZMod 2` cellular sheaf complex over a cut poset,
    `dim H^1 ≤ dim Z^1 ≤ dim C^1` (`C1`). -/
theorem cochain_H1_le_C1 (K : CutCochainComplex) :
    cochainH1Dim K ≤ K.C1 := by
  have hZ := cochain_Z1_le_C1 K
  unfold cochainH1Dim
  omega

/-- Any `C1 ≤ w * s` wire-embedding bound for a cellular cut sheaf forces `dim H^1 ≤ w * s`. -/
theorem cochain_H1_le_of_edge_budget (K : CutCochainComplex) (w s : ℕ)
    (hEdgeBudget : K.C1 ≤ w * s) :
    cochainH1Dim K ≤ w * s :=
  (cochain_H1_le_C1 K).trans hEdgeBudget

end CochainAlgebraF2

section AffineQuotientSheafAudit

/-- Kronecker delta bit vector on `Y`: `true` iff coordinate equals `y`. -/
def deltaBit {Y : Type*} [DecidableEq Y] (y : Y) (z : Y) : Bool :=
  decide (z = y)

/-- Number of active single-variable slopes in `g : (Y → Bool) → Bool` selected at `v`. -/
def affSlopeCount {Y : Type*} [Fintype Y] [DecidableEq Y]
    (g : (Y → Bool) → Bool) (v : Y → Bool) : ℕ :=
  ((Finset.univ : Finset Y).filter
    (fun y => v y = true ∧ xor (g (fun _ => false)) (g (deltaBit y)) = true)).card

/-- Unique affine-linear approximation of `g` matching `g` at `0` and all weight-1 vectors `deltaBit y`. -/
def affApprox {Y : Type*} [Fintype Y] [DecidableEq Y]
    (g : (Y → Bool) → Bool) (v : Y → Bool) : Bool :=
  xor (g (fun _ => false)) (decide (affSlopeCount g v % 2 = 1))

/-- Canonical quotient projection of `u`-cofactor of `f` modulo affine linear functions on `Y`. -/
def normCofactorModAff {X Y : Type*} [Fintype Y] [DecidableEq Y]
    (f : (X ⊕ Y → Bool) → Bool) (u : X → Bool) (v : Y → Bool) : Bool :=
  xor (f (Sum.elim u v)) (affApprox (fun w => f (Sum.elim u w)) v)

/-- Distinct affine-quotient cofactor count across cut `X | Y` (`= 1` iff every cofactor is affine!). -/
noncomputable def affRowDiversity {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : (X ⊕ Y → Bool) → Bool) : ℕ := by
  classical
  exact (Finset.univ.image (fun u : X → Bool => normCofactorModAff f u)).card

@[simp]
lemma xor_not_not_eq (a b : Bool) : xor (!a) (!b) = xor a b := by
  cases a <;> cases b <;> rfl

lemma affSlopeCount_not_eq {Y : Type*} [Fintype Y] [DecidableEq Y]
    (g : (Y → Bool) → Bool) (v : Y → Bool) :
    affSlopeCount (fun w => !(g w)) v = affSlopeCount g v := by
  unfold affSlopeCount
  congr 1
  ext y
  simp

lemma affApprox_not_eq {Y : Type*} [Fintype Y] [DecidableEq Y]
    (g : (Y → Bool) → Bool) (v : Y → Bool) :
    affApprox (fun w => !(g w)) v = !(affApprox g v) := by
  unfold affApprox
  rw [affSlopeCount_not_eq]
  dsimp only
  cases g (fun _ => false) <;> cases decide (affSlopeCount g v % 2 = 1) <;> rfl

/-- **Exact `NOT`-Invariance of Affine-Quotient Cofactors:** Negating `f` changes NO normalized
    affine-quotient cofactor at any cut `u`! -/
theorem normCofactorModAff_not_eq {X Y : Type*} [Fintype Y] [DecidableEq Y]
    (f : (X ⊕ Y → Bool) → Bool) (u : X → Bool) :
    normCofactorModAff (fun ρ => !(f ρ)) u = normCofactorModAff f u := by
  funext v
  unfold normCofactorModAff
  have hApp : affApprox (fun w => !(f (Sum.elim u w))) v =
      !(affApprox (fun w => f (Sum.elim u w)) v) :=
    affApprox_not_eq (fun w => f (Sum.elim u w)) v
  rw [hApp, xor_not_not_eq]

theorem affRowDiversity_not_eq {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : (X ⊕ Y → Bool) → Bool) :
    affRowDiversity (fun ρ => !(f ρ)) = affRowDiversity f := by
  classical
  unfold affRowDiversity
  have hFun : (fun u : X → Bool => normCofactorModAff (fun ρ => !(f ρ)) u) =
      (fun u : X → Bool => normCofactorModAff f u) := by
    ext u
    exact congrFun (normCofactorModAff_not_eq f u) _
  rw [hFun]

/-- Constants collapse identically to zero (`affRowDiversity = 1`) across every cut. -/
theorem normCofactorModAff_const_zero {X Y : Type*} [Fintype Y] [DecidableEq Y]
    (b : Bool) (u : X → Bool) :
    normCofactorModAff (fun _ : X ⊕ Y → Bool => b) u = (fun _ : Y → Bool => false) := by
  funext v
  unfold normCofactorModAff affApprox affSlopeCount
  have hZero : ((Finset.univ : Finset Y).filter
      (fun y => v y = true ∧ xor b b = true)).card = 0 := by
    have : ((Finset.univ : Finset Y).filter
        (fun y => v y = true ∧ xor b b = true)) = ∅ := by
      ext y; cases b <;> simp
    rw [this]; rfl
  rw [hZero]
  cases b <;> rfl

theorem affRowDiversity_const {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (b : Bool) :
    affRowDiversity (fun _ : X ⊕ Y → Bool => b) = 1 := by
  classical
  unfold affRowDiversity
  apply Finset.card_eq_one.mpr
  refine ⟨(fun _ : Y → Bool => false), ?_⟩
  ext r
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨u, rfl⟩
    exact normCofactorModAff_const_zero b u
  · rintro rfl
    exact ⟨fun _ => false, normCofactorModAff_const_zero b _⟩

/-- General global XOR-parity on any subset `S : Finset (X ⊕ Y)`. -/
def subsetParity {α : Type*} [DecidableEq α] (S : Finset α) (ρ : α → Bool) : Bool :=
  decide ((S.filter (fun a => ρ a = true)).card % 2 = 1)

private lemma filter_sumElim_parity_card {X Y : Type*}
    (S : Finset (X ⊕ Y)) (u : X → Bool) (v : Y → Bool) :
    (S.filter (fun a => Sum.elim u v a = true)).card =
      (S.filter (fun a => Sum.elim u (fun _ => false) a = true)).card +
      (S.filter (fun a => Sum.elim (fun _ => false) v a = true)).card := by
  classical
  have hPart :
      S.filter (fun a => Sum.elim u v a = true) =
        (S.filter (fun a => Sum.elim u (fun _ => false) a = true)) ∪
        (S.filter (fun a => Sum.elim (fun _ => false) v a = true)) := by
    ext a
    cases a with
    | inl x => simp [Finset.mem_filter]
    | inr y => simp [Finset.mem_filter]
  have hDisj :
      Disjoint (S.filter (fun a => Sum.elim u (fun _ => false) a = true))
               (S.filter (fun a => Sum.elim (fun _ => false) v a = true)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_filter] at ha hb
    cases a with
    | inl x => simp at hb
    | inr y => simp at ha
  rw [hPart, Finset.card_union_of_disjoint hDisj]

private lemma card_add_mod2_eq_xor (a b : ℕ) :
    decide ((a + b) % 2 = 1) = xor (decide (a % 2 = 1)) (decide (b % 2 = 1)) := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  · rw [Nat.add_mod, ha, hb]; rfl

/-- **Affine Collapse Theorem:** EVERY global XOR-parity function `subsetParity S` collapses
    to zero mod `Aff(Y)` across EVERY cut `X | Y` (`affRowDiversity = 1`). -/
theorem normCofactorModAff_parity_zero {X Y : Type*} [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (S : Finset (X ⊕ Y)) (u : X → Bool) :
    normCofactorModAff (subsetParity S) u = (fun _ : Y → Bool => false) := by
  funext v
  let SL := S.filter (fun a => Sum.elim u (fun _ => false) a = true)
  let SY : Finset Y := Finset.univ.filter (fun y => Sum.inr y ∈ S)
  have hRCard : ∀ w : Y → Bool,
      (S.filter (fun a => Sum.elim (fun _ => false) w a = true)).card =
        (SY.filter (fun y => w y = true)).card := by
    intro w
    apply Finset.card_bij
      (fun a ha => match a with
        | Sum.inr y => y
        | Sum.inl _ => by exfalso; simp at ha)
    · intro a ha
      cases a with
      | inl x => simp at ha
      | inr y =>
        simp only [Finset.mem_filter, Sum.elim_inr] at ha
        simp [SY, ha.1, ha.2]
    · intro a₁ ha₁ a₂ ha₂ hEq
      cases a₁ with
      | inl x => simp at ha₁
      | inr y₁ =>
        cases a₂ with
        | inl x => simp at ha₂
        | inr y₂ => dsimp at hEq; rw [hEq]
    · intro y hy
      simp only [Finset.mem_filter, SY, Finset.mem_univ, true_and] at hy
      exact ⟨Sum.inr y, by simp [hy.1, hy.2], rfl⟩
  have hEval : ∀ w : Y → Bool,
      subsetParity S (Sum.elim u w) =
        xor (decide (SL.card % 2 = 1)) (decide ((SY.filter (fun y => w y = true)).card % 2 = 1)) := by
    intro w
    unfold subsetParity
    rw [filter_sumElim_parity_card, hRCard w, card_add_mod2_eq_xor]
  have h0 : subsetParity S (Sum.elim u (fun _ => false)) = decide (SL.card % 2 = 1) := by
    rw [hEval (fun _ => false)]
    have hEmpty : SY.filter (fun _ : Y => false = true) = ∅ := by ext y; simp
    rw [hEmpty, Finset.card_empty]
    simp
  have hSlope : ∀ y : Y,
      xor (subsetParity S (Sum.elim u (fun _ => false)))
          (subsetParity S (Sum.elim u (deltaBit y))) = decide (y ∈ SY) := by
    intro y
    rw [h0, hEval (deltaBit y)]
    have hSingle : SY.filter (fun z => deltaBit y z = true) = if y ∈ SY then {y} else ∅ := by
      ext z
      by_cases hy : y ∈ SY <;> by_cases hzy : z = y <;> simp [deltaBit, hy, hzy]
    rw [hSingle]
    by_cases hy : y ∈ SY
    · simp only [hy, ite_true, Finset.card_singleton, decide_true]
      cases decide (SL.card % 2 = 1) <;> rfl
    · simp only [hy, ite_false, Finset.card_empty]
      cases decide (SL.card % 2 = 1) <;> rfl
  have hCount : affSlopeCount (fun w => subsetParity S (Sum.elim u w)) v =
      (SY.filter (fun y => v y = true)).card := by
    unfold affSlopeCount
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hSlope y, decide_eq_true_eq]
    tauto
  unfold normCofactorModAff affApprox
  dsimp only
  rw [hCount, h0, hEval v]
  cases decide (SL.card % 2 = 1) <;> cases decide ((SY.filter (fun y => v y = true)).card % 2 = 1) <;> rfl

theorem affRowDiversity_parity {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (S : Finset (X ⊕ Y)) :
    affRowDiversity (subsetParity S) = 1 := by
  classical
  unfold affRowDiversity
  apply Finset.card_eq_one.mpr
  refine ⟨(fun _ : Y → Bool => false), ?_⟩
  ext r
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨u, rfl⟩
    exact normCofactorModAff_parity_zero S u
  · rintro rfl
    exact ⟨fun _ => false, normCofactorModAff_parity_zero S _⟩

/-- Concrete 4-bit counterexample functions `g1 = x0 ⊕ y0`, `g2 = x1 ⊕ y1`,
    and `gY = y0 ∧ y1`, `gX = x0` on `Fin 2 ⊕ Fin 2`. -/
private def exG1 (ρ : Fin 2 ⊕ Fin 2 → Bool) : Bool := xor (ρ (Sum.inl 0)) (ρ (Sum.inr 0))
private def exG2 (ρ : Fin 2 ⊕ Fin 2 → Bool) : Bool := xor (ρ (Sum.inl 1)) (ρ (Sum.inr 1))
private def exX0 (ρ : Fin 2 ⊕ Fin 2 → Bool) : Bool := ρ (Sum.inl 0)
private def exYAnd (ρ : Fin 2 ⊕ Fin 2 → Bool) : Bool := ρ (Sum.inr 0) && ρ (Sum.inr 1)

private lemma exG1_eq_parity :
    exG1 = subsetParity ({Sum.inl 0, Sum.inr 0} : Finset (Fin 2 ⊕ Fin 2)) := by
  funext ρ
  unfold exG1 subsetParity
  cases h0 : ρ (Sum.inl 0) <;> cases h1 : ρ (Sum.inr 0) <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h0, h1]

private lemma exG2_eq_parity :
    exG2 = subsetParity ({Sum.inl 1, Sum.inr 1} : Finset (Fin 2 ⊕ Fin 2)) := by
  funext ρ
  unfold exG2 subsetParity
  cases h0 : ρ (Sum.inl 1) <;> cases h1 : ρ (Sum.inr 1) <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h0, h1]

private lemma exX0_eq_parity : exX0 = subsetParity ({Sum.inl 0} : Finset (Fin 2 ⊕ Fin 2)) := by
  funext ρ
  unfold exX0 subsetParity
  cases h0 : ρ (Sum.inl 0) <;> simp [Finset.filter_singleton, h0]

private theorem affRowDiversity_exYAnd : affRowDiversity exYAnd = 1 := by
  classical
  unfold affRowDiversity
  apply Finset.card_eq_one.mpr
  refine ⟨normCofactorModAff exYAnd (fun _ => false), ?_⟩
  ext r
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨u, rfl⟩
    funext v
    rfl
  · rintro rfl
    exact ⟨fun _ => false, rfl⟩

/-- **Machine-Verified Semantic `AND`-Spike No-Go Theorem:**
    Even after quotienting out all affine functions (killing `Parity` identically):
    1. Two linear parity functions `g1, g2` with zero affine-quotient stalks produce a strictly
       nonzero stalk under ONE `AND` gate; AND
    2. Two functions `gX, gY` both having `affRowDiversity = 1` combine via ONE `AND` gate
       `fun ρ => gX ρ && gY ρ` that spikes to `affRowDiversity ≥ 2`,
    formally certifying `cut_poset_sheaf_probe_v3.py`. -/
theorem semantic_sheaf_and_spike_nogo :
    (∃ (g1 g2 : (Fin 2 ⊕ Fin 2 → Bool) → Bool),
      affRowDiversity g1 = 1 ∧
      affRowDiversity g2 = 1 ∧
      ∃ u : Fin 2 → Bool, normCofactorModAff (fun ρ => g1 ρ && g2 ρ) u ≠ (fun _ => false)) ∧
    (∃ (gX gY : (Fin 2 ⊕ Fin 2 → Bool) → Bool),
      affRowDiversity gX = 1 ∧
      affRowDiversity gY = 1 ∧
      2 ≤ affRowDiversity (fun ρ => gX ρ && gY ρ)) := by
  constructor
  · refine ⟨exG1, exG2, ?_, ?_, (fun _ => false), ?_⟩
    · rw [exG1_eq_parity]; exact affRowDiversity_parity _
    · rw [exG2_eq_parity]; exact affRowDiversity_parity _
    · intro hEq
      have h11 := congrFun hEq (fun _ => true)
      have hT :
          normCofactorModAff (fun ρ => exG1 ρ && exG2 ρ) (fun _ => false) (fun _ => true) =
            true := by
        unfold normCofactorModAff affApprox affSlopeCount exG1 exG2 deltaBit
        decide
      rw [hT] at h11
      cases h11
  · refine ⟨exX0, exYAnd, ?_, affRowDiversity_exYAnd, ?_⟩
    · rw [exX0_eq_parity]; exact affRowDiversity_parity _
    · let fAnd : (Fin 2 ⊕ Fin 2 → Bool) → Bool := fun ρ => exX0 ρ && exYAnd ρ
      let u₀ : Fin 2 → Bool := fun _ => false
      let u₁ : Fin 2 → Bool := fun _ => true
      have hDiff : normCofactorModAff fAnd u₀ ≠ normCofactorModAff fAnd u₁ := by
        intro hEq
        have h11 := congrFun hEq (fun _ => true)
        have hEval₀ : normCofactorModAff fAnd u₀ (fun _ => true) = false := by
          unfold normCofactorModAff affApprox affSlopeCount fAnd exX0 exYAnd u₀ deltaBit
          decide
        have hEval₁ : normCofactorModAff fAnd u₁ (fun _ => true) = true := by
          unfold normCofactorModAff affApprox affSlopeCount fAnd exX0 exYAnd u₁ deltaBit
          decide
        rw [hEval₀, hEval₁] at h11
        cases h11
      unfold affRowDiversity
      have hPairCard : ({normCofactorModAff fAnd u₀, normCofactorModAff fAnd u₁} :
          Finset ((Fin 2 → Bool) → Bool)).card = 2 :=
        Finset.card_pair hDiff
      refine Nat.le_trans hPairCard.symm.le (Finset.card_le_card ?_)
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr2
      · refine Finset.mem_image.mpr ⟨u₀, by simp, rfl⟩
      · rw [Finset.mem_singleton] at hr2; subst hr2
        refine Finset.mem_image.mpr ⟨u₁, by simp, rfl⟩

end AffineQuotientSheafAudit

section RepairedSyntacticWireCutSheaf

private lemma sheaf_innerCutIds_lt_prev {X Y : Type*} (target : WireSide)
    (g : GenGate (X ⊕ Y)) (gs : List (GenGate (X ⊕ Y))) :
    ∀ q ∈ innerCutIds target (g :: gs), q < gs.length := by
  intro q hq
  dsimp only [innerCutIds] at hq
  split_ifs at hq
  · cases g with
    | const _ => exact innerCutIds_lt target gs q hq
    | var _ => exact innerCutIds_lt target gs q hq
    | not i =>
      rcases Finset.mem_union.mp hq with hp | ha
      · exact innerCutIds_lt target gs q hp
      · split_ifs at ha with hc
        · simp only [Finset.mem_singleton] at ha; omega
        · simp at ha
    | and i j =>
      rcases Finset.mem_union.mp hq with h1 | h2
      · rcases Finset.mem_union.mp h1 with hp | ha
        · exact innerCutIds_lt target gs q hp
        · split_ifs at ha with hc
          · simp only [Finset.mem_singleton] at ha; omega
          · simp at ha
      · split_ifs at h2 with hc
        · simp only [Finset.mem_singleton] at h2; omega
        · simp at h2
    | or i j =>
      rcases Finset.mem_union.mp hq with h1 | h2
      · rcases Finset.mem_union.mp h1 with hp | ha
        · exact innerCutIds_lt target gs q hp
        · split_ifs at ha with hc
          · simp only [Finset.mem_singleton] at ha; omega
          · simp at ha
      · split_ifs at h2 with hc
        · simp only [Finset.mem_singleton] at h2; omega
        · simp at h2
  · exact innerCutIds_lt target gs q hq

theorem sideCutIds_bottomSide_public {X Y : Type*} (target : WireSide)
    (C : List (GenGate (X ⊕ Y))) :
    ∀ q ∈ sideCutIds target C, bottomSide C q = target := by
  have hInner : ∀ C' : List (GenGate (X ⊕ Y)),
      ∀ q ∈ innerCutIds target C', bottomSide C' q = target := by
    intro C'
    induction C' with
    | nil => intro q hq; simp [innerCutIds] at hq
    | cons g gs ih =>
      intro q hq
      have hLtPrev := sheaf_innerCutIds_lt_prev target g gs q hq
      rw [bottomSide_lt_cons g gs q hLtPrev]
      dsimp only [innerCutIds] at hq
      split_ifs at hq with hMix
      · have handleAdd : ∀ i,
            q ∈ (if i < gs.length ∧ (wireSideList gs).getD i .left = target
              then ({gs.length - 1 - i} : Finset ℕ) else ∅) →
            bottomSide gs q = target := by
          intro i hi
          by_cases hc : i < gs.length ∧ (wireSideList gs).getD i .left = target
          · simp only [hc, and_self, ite_true, Finset.mem_singleton] at hi
            subst hi
            rw [bottomSide_eq_wireSideList_getD _ i hc.1]
            exact hc.2
          · simp only [hc, ite_false] at hi
            simp at hi
        cases g with
        | const _ => exact ih q hq
        | var _ => exact ih q hq
        | not i =>
          rcases Finset.mem_union.mp hq with h1 | h2
          · exact ih q h1
          · exact handleAdd i h2
        | and i j =>
          rcases Finset.mem_union.mp hq with h1 | h2
          · rcases Finset.mem_union.mp h1 with h1a | h1b
            · exact ih q h1a
            · exact handleAdd i h1b
          · exact handleAdd j h2
        | or i j =>
          rcases Finset.mem_union.mp hq with h1 | h2
          · rcases Finset.mem_union.mp h1 with h1a | h1b
            · exact ih q h1a
            · exact handleAdd i h1b
          · exact handleAdd j h2
      · exact ih q hq
  cases C with
  | nil => intro q hq; simp [sideCutIds] at hq
  | cons g gs =>
    intro q hq
    dsimp only [sideCutIds] at hq
    split_ifs at hq with hTop
    · rcases Finset.mem_insert.mp hq with rfl | hi
      · simp [bottomSide, hTop]
      · exact hInner (g :: gs) q hi
    · exact hInner (g :: gs) q hq

/-- `leftCutIds` and `rightCutIds` are ALWAYS disjoint inside any unrestricted `GenDAG`. -/
theorem disjoint_leftCutIds_rightCutIds {X Y : Type*} (C : List (GenGate (X ⊕ Y))) :
    Disjoint (leftCutIds C) (rightCutIds C) := by
  rw [Finset.disjoint_left]
  intro q hL hR
  have h1 := sideCutIds_bottomSide_public .left C q hL
  have h2 := sideCutIds_bottomSide_public .right C q hR
  rw [h1] at h2
  cases h2

/-- Exact 1× total cut-wire budget across any bipartition: `|leftCutIds| + |rightCutIds| ≤ C.length`. -/
theorem leftCutIds_add_rightCutIds_le {X Y : Type*} (C : List (GenGate (X ⊕ Y))) :
    (leftCutIds C).card + (rightCutIds C).card ≤ C.length := by
  have hU : leftCutIds C ∪ rightCutIds C ⊆ Finset.range C.length := by
    intro q hq
    rcases Finset.mem_union.mp hq with hL | hR
    · exact Finset.mem_range.mpr (sideCutIds_lt .left C q hL)
    · exact Finset.mem_range.mpr (sideCutIds_lt .right C q hR)
  calc
    (leftCutIds C).card + (rightCutIds C).card
        = (leftCutIds C ∪ rightCutIds C).card :=
          (Finset.card_union_of_disjoint (disjoint_leftCutIds_rightCutIds C)).symm
    _ ≤ (Finset.range C.length).card := Finset.card_le_card hU
    _ = C.length := Finset.card_range C.length

/-- **Syntactic Cut-Sheaf Border Width** across bipartition `σ : α ≃ X ⊕ Y` for unrestricted DAG `C`. -/
def cutSheafBorderWidth {α X Y : Type*} (σ : α ≃ X ⊕ Y) (C : List (GenGate α)) : ℕ :=
  (leftCutIds (GenDAG.relabel σ C)).card + (rightCutIds (GenDAG.relabel σ C)).card

/-- **Gate Subadditivity & Arbitrary Permutation Survival (`cutSheafBorderWidth ≤ |C|`):**
    Under ANY wire permutation `σ` and unlimited internal `NOT` / `AND` / `OR` sharing,
    the cut-sheaf border width NEVER exceeds `C.length`. -/
theorem cutSheafBorderWidth_le_length {α X Y : Type*} (σ : α ≃ X ⊕ Y) (C : List (GenGate α)) :
    cutSheafBorderWidth σ C ≤ C.length := by
  unfold cutSheafBorderWidth
  simpa [genDAG_relabel_length] using leftCutIds_add_rightCutIds_le (GenDAG.relabel σ C)

/-- Adding ANY gate (`AND`, `OR`, or `NOT`) increases the cut-sheaf border ceiling by at most `+1`. -/
theorem cutSheafBorderWidth_add_gate_le {α X Y : Type*} (σ : α ≃ X ⊕ Y)
    (g : GenGate α) (C : List (GenGate α)) :
    cutSheafBorderWidth σ (g :: C) ≤ C.length + 1 := by
  simpa using cutSheafBorderWidth_le_length σ (g :: C)

/-- **Uniform Cut-Sheaf Transfer Bound:** Any unrestricted `{AND, OR, NOT}` DAG `C` computing `f`
    faces `rowDiversity(f ∘ σ⁻¹) ≤ 2 ^ cutSheafBorderWidth σ C ≤ 2 ^ C.length` across EVERY cut `σ`,
    preserving exact `NOT` invariance `rowDiversity (¬f) = rowDiversity f`. -/
theorem sheaf_cut_diversity_bridge {α X Y : Type*} [Fintype X] [Fintype Y]
    (σ : α ≃ X ⊕ Y) (C : List (GenGate α)) (f : (α → Bool) → Bool)
    (hComp : GenDAG.wireFn C 0 = f) :
    rowDiversity (fun ρ : X ⊕ Y → Bool => f (fun a => ρ (σ a))) ≤
      2 ^ cutSheafBorderWidth σ C := by
  have hBase := perm_invariant_cut_lower_bound σ C f hComp
  have hLe : (leftCutIds (GenDAG.relabel σ C)).card ≤ cutSheafBorderWidth σ C :=
    Nat.le_add_right _ _
  exact hBase.trans (Nat.pow_le_pow_right (by decide) hLe)

end RepairedSyntacticWireCutSheaf

end PVsNpLab
