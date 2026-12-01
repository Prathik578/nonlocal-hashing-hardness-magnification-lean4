import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import PVsNpLab.SymmetryCircuitObstruction

/-!
# Unrestricted Cut-Information & Permutation-Invariant Wire Bottlenecks (Angle 1)

Literature Borrowed & Cited:
1. Guangxu Yang & Jiapeng Zhang (`arXiv:2506.12420v1`, 2025), *Deterministic Lifting Theorems for
   One-Way Number-on-Forehead Communication* (`Theorem 1.3`, `GIP` cylinder-intersection extractor).
2. Guangxu Yang & Jiapeng Zhang (`arXiv:2603.22795v1`, 2026), *Exponential Separation of Quantum
   and Classical One-Way Numbers-on-Forehead Communication* (`[Val77, PRS97, HG90]` circuit tradeoffs).
3. Pachara Sawettamalya (`arXiv:2611.16192v1`, Nov 2026), *Weak Composition Theorems for
   Randomized Communication* (`Lifting-by-Influence`).

Machine-Verified Results (zero `sorry`):
1. **Arbitrary Adversarial Wire Relabeling on Shared-Wire DAGs (`GenDAG`):**
   `GenGate.relabel`, `GenDAG.relabel`, `genDAG_relabel_length`, `genDAG_relabel_evalPrefix`,
   `genDAG_relabel_wireFn` — proves exact gate-count preservation and semantic pullback across
   any wire permutation `σ : α → β`.
2. **Exact Gate-Boundary Cut Decomposition (`WireSide`, `leftCutIds`, `rightCutIds`):**
   Classifies every gate bottom-up into `.left` (depends only on `X`), `.right` (depends only on `Y`),
   or `.mixed` (unrestricted `{AND, OR, NOT}` interaction), proving `wireFn_left_indep_right` and
   `wireFn_right_indep_left` even with unlimited internal `NOT` gates and arbitrary DAG sharing.
3. **Cut-Transfer Factorization & Communication/Row-Diversity Bound:**
   `cutBottomEval_agrees` proves that `GenDAG.wireFn C 0 (Sum.elim u v)` factors completely through
   the `(leftCutIds C).card + (rightCutIds C).card` boundary bits crossing between `Left`/`Right`
   subcircuits and `.mixed` gates. Consequently `dag_rowDiversity_le_two_pow_leftCut` shows
   `rowDiversity ≤ 2 ^ (leftCutIds C).card` regardless of `NOT` depth or internal sharing!
4. **Unlimited-`NOT` & Arbitrary-Permutation Invariance:**
   `rowDiversity_not_eq` (`rowDiversity (¬f) = rowDiversity f`) and
   `perm_invariant_cut_lower_bound` (for EVERY adversarial permutation `σ : α ≃ X ⊕ Y`,
   `rowDiversity (f ∘ σ.symm) ≤ 2 ^ (leftCutIds (GenDAG.relabel σ C)).card`).
5. **Prefix-Suffix Topological DAG Cut (`dag_prefix_suffix_transfer`) & Fan-in Bound:**
   Splitting `C = C_top ++ C_bot` bounds the state interface crossing from `C_bot` to `C_top`,
   and `dag_total_wire_references_le` (`≤ 2 * C.length`) grounds Angle 3 fan-out bottlenecks.
-/

namespace PVsNpLab

section UnrestrictedRelabeling

/-- Relabel input variable references inside a single `GenGate`. -/
def GenGate.relabel {α β : Type*} (σ : α → β) : GenGate α → GenGate β
  | .const b => .const b
  | .var x => .var (σ x)
  | .not i => .not i
  | .and i j => .and i j
  | .or i j => .or i j

/-- Relabel all input variables in an arbitrary `{AND, OR, NOT}` DAG with zero size change. -/
def GenDAG.relabel {α β : Type*} (σ : α → β) (C : List (GenGate α)) : List (GenGate β) :=
  C.map (GenGate.relabel σ)

@[simp]
theorem genDAG_relabel_length {α β : Type*} (σ : α → β) (C : List (GenGate α)) :
    (GenDAG.relabel σ C).length = C.length :=
  List.length_map _

@[simp]
theorem evalPrefix_length {α : Type*} (ρ : α → Bool) (C : List (GenGate α)) :
    (GenDAG.evalPrefix ρ C).length = C.length := by
  induction C with
  | nil => rfl
  | cons g gs ih => simp [GenDAG.evalPrefix, ih]

theorem genDAG_relabel_evalPrefix {α β : Type*} (σ : α → β) (C : List (GenGate α))
    (ρ : β → Bool) :
    GenDAG.evalPrefix ρ (GenDAG.relabel σ C) =
      GenDAG.evalPrefix (fun a => ρ (σ a)) C := by
  induction C with
  | nil => rfl
  | cons g gs ih =>
    change
      GenDAG.evalPrefix ρ (GenGate.relabel σ g :: GenDAG.relabel σ gs) =
        GenDAG.evalPrefix (fun a => ρ (σ a)) (g :: gs)
    cases g <;> simp [GenDAG.evalPrefix, GenGate.relabel, ih]

theorem genDAG_relabel_wireFn {α β : Type*} (σ : α → β) (C : List (GenGate α))
    (k : ℕ) (ρ : β → Bool) :
    GenDAG.wireFn (GenDAG.relabel σ C) k ρ =
      GenDAG.wireFn C k (fun a => ρ (σ a)) := by
  simp [GenDAG.wireFn, genDAG_relabel_evalPrefix]

end UnrestrictedRelabeling

section BipartiteGateBoundary

/-- Wire side relative to an arbitrary input bipartition `X ⊕ Y`. -/
inductive WireSide where
  | left
  | right
  | mixed
  deriving DecidableEq, Repr

/-- Combine two child wire sides across a binary `{AND, OR}` gate. -/
def combineSide : WireSide → WireSide → WireSide
  | .left, .left => .left
  | .right, .right => .right
  | _, _ => .mixed

/-- Classify a gate `g` given the side list `sPrev` of all earlier wires (`gs`).
    Out-of-bounds references default to `false` (constant, independent of `Y` -> `.left`). -/
def gateSide {X Y : Type*} (g : GenGate (X ⊕ Y)) (sPrev : List WireSide) : WireSide :=
  match g with
  | .const _ => .left
  | .var (.inl _) => .left
  | .var (.inr _) => .right
  | .not i => sPrev.getD i .left
  | .and i j => combineSide (sPrev.getD i .left) (sPrev.getD j .left)
  | .or i j => combineSide (sPrev.getD i .left) (sPrev.getD j .left)

/-- Prefix-aligned wire side list mirroring `GenDAG.evalPrefix`. -/
def wireSideList {X Y : Type*} : List (GenGate (X ⊕ Y)) → List WireSide
  | [] => []
  | g :: gs =>
    let sPrev := wireSideList gs
    gateSide g sPrev :: sPrev

@[simp]
theorem wireSideList_length {X Y : Type*} (C : List (GenGate (X ⊕ Y))) :
    (wireSideList C).length = C.length := by
  induction C with
  | nil => rfl
  | cons g gs ih => simp [wireSideList, ih]

/-- **One-Sided Wire Independence Under Unlimited `NOT`s & Sharing (`Left`):**
    Any gate classified `.left` computes a value completely independent of `v : Y → Bool`. -/
theorem wireFn_left_indep_right {X Y : Type*} (C : List (GenGate (X ⊕ Y)))
    (u : X → Bool) (v₁ v₂ : Y → Bool) :
    ∀ k, (wireSideList C).getD k .left = .left →
      GenDAG.wireFn C k (Sum.elim u v₁) = GenDAG.wireFn C k (Sum.elim u v₂) := by
  induction C with
  | nil =>
    intro k _
    rfl
  | cons g gs ih =>
    intro k hk
    cases k with
    | zero =>
      change
        (GenDAG.evalPrefix (Sum.elim u v₁) (g :: gs)).headD false =
        (GenDAG.evalPrefix (Sum.elim u v₂) (g :: gs)).headD false
      have hk' : gateSide g (wireSideList gs) = .left := hk
      cases g with
      | const b => rfl
      | var z =>
        cases z with
        | inl x => rfl
        | inr y => simp [gateSide] at hk'
      | not i =>
        dsimp only [gateSide] at hk'
        have hi := ih i hk'
        simp only [GenDAG.wireFn] at hi
        simp only [GenDAG.evalPrefix, List.headD_cons]
        rw [hi]
      | and i j =>
        dsimp only [gateSide] at hk'
        have hLR : (wireSideList gs).getD i .left = .left ∧
            (wireSideList gs).getD j .left = .left := by
          cases h1 : (wireSideList gs).getD i .left <;>
          cases h2 : (wireSideList gs).getD j .left <;>
          rw [h1, h2] at hk' <;> simp [combineSide] at hk' ⊢
        have hi := ih i hLR.1
        have hj := ih j hLR.2
        simp only [GenDAG.wireFn] at hi hj
        simp only [GenDAG.evalPrefix, List.headD_cons]
        rw [hi, hj]
      | or i j =>
        dsimp only [gateSide] at hk'
        have hLR : (wireSideList gs).getD i .left = .left ∧
            (wireSideList gs).getD j .left = .left := by
          cases h1 : (wireSideList gs).getD i .left <;>
          cases h2 : (wireSideList gs).getD j .left <;>
          rw [h1, h2] at hk' <;> simp [combineSide] at hk' ⊢
        have hi := ih i hLR.1
        have hj := ih j hLR.2
        simp only [GenDAG.wireFn] at hi hj
        simp only [GenDAG.evalPrefix, List.headD_cons]
        rw [hi, hj]
    | succ k' =>
      have hk' : (wireSideList gs).getD k' .left = .left := hk
      exact ih k' hk'

/-- **One-Sided Wire Independence Under Unlimited `NOT`s & Sharing (`Right`):**
    Any gate classified `.right` computes a value completely independent of `u : X → Bool`. -/
theorem wireFn_right_indep_left {X Y : Type*} (C : List (GenGate (X ⊕ Y)))
    (u₁ u₂ : X → Bool) (v : Y → Bool) :
    ∀ k, (wireSideList C).getD k .left = .right →
      GenDAG.wireFn C k (Sum.elim u₁ v) = GenDAG.wireFn C k (Sum.elim u₂ v) := by
  induction C with
  | nil =>
    intro k hk
    simp [wireSideList] at hk
  | cons g gs ih =>
    intro k hk
    cases k with
    | zero =>
      change
        (GenDAG.evalPrefix (Sum.elim u₁ v) (g :: gs)).headD false =
        (GenDAG.evalPrefix (Sum.elim u₂ v) (g :: gs)).headD false
      have hk' : gateSide g (wireSideList gs) = .right := hk
      cases g with
      | const b => simp [gateSide] at hk'
      | var z =>
        cases z with
        | inl x => simp [gateSide] at hk'
        | inr y => rfl
      | not i =>
        dsimp only [gateSide] at hk'
        have hi := ih i hk'
        simp only [GenDAG.wireFn] at hi
        simp only [GenDAG.evalPrefix, List.headD_cons]
        rw [hi]
      | and i j =>
        dsimp only [gateSide] at hk'
        have hLR : (wireSideList gs).getD i .left = .right ∧
            (wireSideList gs).getD j .left = .right := by
          cases h1 : (wireSideList gs).getD i .left <;>
          cases h2 : (wireSideList gs).getD j .left <;>
          rw [h1, h2] at hk' <;> simp [combineSide] at hk' ⊢
        have hi := ih i hLR.1
        have hj := ih j hLR.2
        simp only [GenDAG.wireFn] at hi hj
        simp only [GenDAG.evalPrefix, List.headD_cons]
        rw [hi, hj]
      | or i j =>
        dsimp only [gateSide] at hk'
        have hLR : (wireSideList gs).getD i .left = .right ∧
            (wireSideList gs).getD j .left = .right := by
          cases h1 : (wireSideList gs).getD i .left <;>
          cases h2 : (wireSideList gs).getD j .left <;>
          rw [h1, h2] at hk' <;> simp [combineSide] at hk' ⊢
        have hi := ih i hLR.1
        have hj := ih j hLR.2
        simp only [GenDAG.wireFn] at hi hj
        simp only [GenDAG.evalPrefix, List.headD_cons]
        rw [hi, hj]
    | succ k' =>
      have hk' : (wireSideList gs).getD k' .left = .right := hk
      exact ih k' hk'

/-- Permanent bottom-indexed wire value in `C` (`q = 0` is deepest/tail gate). -/
def bottomWire {α : Type*} : List (GenGate α) → ℕ → (α → Bool) → Bool
  | [], _, _ => false
  | g :: gs, q, ρ =>
    if q = gs.length then
      (GenDAG.evalPrefix ρ (g :: gs)).headD false
    else
      bottomWire gs q ρ

/-- Permanent bottom-indexed wire side classification in `C`. -/
def bottomSide {X Y : Type*} : List (GenGate (X ⊕ Y)) → ℕ → WireSide
  | [], _ => .left
  | g :: gs, q =>
    if q = gs.length then
      gateSide g (wireSideList gs)
    else
      bottomSide gs q

theorem bottomWire_eq_evalPrefix_getD {α : Type*} (C : List (GenGate α)) (ρ : α → Bool) :
    ∀ i, i < C.length →
      bottomWire C (C.length - 1 - i) ρ = (GenDAG.evalPrefix ρ C).getD i false := by
  induction C with
  | nil =>
    intro i hi
    simp at hi
  | cons g gs ih =>
    intro i hi
    cases i with
    | zero =>
      have hId : (g :: gs).length - 1 - 0 = gs.length := by simp
      rw [hId]
      simp [bottomWire, GenDAG.evalPrefix]
    | succ i' =>
      have hi' : i' < gs.length := by simp at hi; omega
      have hLt : gs.length - 1 - i' < gs.length := by omega
      have hNe : gs.length - 1 - i' ≠ gs.length := Nat.ne_of_lt hLt
      have hId : (g :: gs).length - 1 - (i' + 1) = gs.length - 1 - i' := by
        simp; omega
      rw [hId]
      simp only [bottomWire, if_neg hNe]
      exact ih i' hi'

theorem bottomSide_eq_wireSideList_getD {X Y : Type*} (C : List (GenGate (X ⊕ Y))) :
    ∀ i, i < C.length →
      bottomSide C (C.length - 1 - i) = (wireSideList C).getD i .left := by
  induction C with
  | nil =>
    intro i hi
    simp at hi
  | cons g gs ih =>
    intro i hi
    cases i with
    | zero =>
      have hId : (g :: gs).length - 1 - 0 = gs.length := by simp
      rw [hId]
      simp [bottomSide, wireSideList]
    | succ i' =>
      have hi' : i' < gs.length := by simp at hi; omega
      have hLt : gs.length - 1 - i' < gs.length := by omega
      have hNe : gs.length - 1 - i' ≠ gs.length := Nat.ne_of_lt hLt
      have hId : (g :: gs).length - 1 - (i' + 1) = gs.length - 1 - i' := by
        simp; omega
      rw [hId]
      simp only [bottomSide, if_neg hNe]
      exact ih i' hi'

theorem bottomWire_lt_cons {α : Type*} (g : GenGate α) (gs : List (GenGate α))
    (q : ℕ) (hq : q < gs.length) (ρ : α → Bool) :
    bottomWire (g :: gs) q ρ = bottomWire gs q ρ := by
  simp [bottomWire, Nat.ne_of_lt hq]

theorem bottomSide_lt_cons {X Y : Type*} (g : GenGate (X ⊕ Y)) (gs : List (GenGate (X ⊕ Y)))
    (q : ℕ) (hq : q < gs.length) :
    bottomSide (g :: gs) q = bottomSide gs q := by
  simp [bottomSide, Nat.ne_of_lt hq]

theorem bottomWire_left_indep_right {X Y : Type*} (C : List (GenGate (X ⊕ Y)))
    (q : ℕ) (hq : q < C.length) (hSide : bottomSide C q = .left)
    (u : X → Bool) (v₁ v₂ : Y → Bool) :
    bottomWire C q (Sum.elim u v₁) = bottomWire C q (Sum.elim u v₂) := by
  let i := C.length - 1 - q
  have hi : i < C.length := by omega
  have hqEq : C.length - 1 - i = q := by omega
  rw [← hqEq, bottomWire_eq_evalPrefix_getD _ _ i hi, bottomWire_eq_evalPrefix_getD _ _ i hi]
  rw [← hqEq, bottomSide_eq_wireSideList_getD _ i hi] at hSide
  exact wireFn_left_indep_right C u v₁ v₂ i hSide

theorem bottomWire_right_indep_left {X Y : Type*} (C : List (GenGate (X ⊕ Y)))
    (q : ℕ) (hq : q < C.length) (hSide : bottomSide C q = .right)
    (u₁ u₂ : X → Bool) (v : Y → Bool) :
    bottomWire C q (Sum.elim u₁ v) = bottomWire C q (Sum.elim u₂ v) := by
  let i := C.length - 1 - q
  have hi : i < C.length := by omega
  have hqEq : C.length - 1 - i = q := by omega
  rw [← hqEq, bottomWire_eq_evalPrefix_getD _ _ i hi, bottomWire_eq_evalPrefix_getD _ _ i hi]
  rw [← hqEq, bottomSide_eq_wireSideList_getD _ i hi] at hSide
  exact wireFn_right_indep_left C u₁ u₂ v i hSide

/-- Collect all bottom-IDs `q` of wires having `target` side (`left` or `right`) that
    directly feed into any `.mixed` gate inside `C`. -/
def innerCutIds {X Y : Type*} (target : WireSide) : List (GenGate (X ⊕ Y)) → Finset ℕ
  | [] => ∅
  | g :: gs =>
    let prev := innerCutIds target gs
    let sPrev := wireSideList gs
    if gateSide g sPrev = .mixed then
      let addIf (i : ℕ) : Finset ℕ :=
        if i < gs.length ∧ sPrev.getD i .left = target then {gs.length - 1 - i} else ∅
      match g with
      | .const _ => prev
      | .var _ => prev
      | .not i => prev ∪ addIf i
      | .and i j => prev ∪ addIf i ∪ addIf j
      | .or i j => prev ∪ addIf i ∪ addIf j
    else
      prev

/-- Full crossing boundary wire set (including the top output wire if it itself lies on `target`). -/
def sideCutIds {X Y : Type*} (target : WireSide) (C : List (GenGate (X ⊕ Y))) : Finset ℕ :=
  match C with
  | [] => ∅
  | g :: gs =>
    let inner := innerCutIds target (g :: gs)
    if gateSide g (wireSideList gs) = target then insert gs.length inner else inner

abbrev leftCutIds {X Y : Type*} (C : List (GenGate (X ⊕ Y))) : Finset ℕ :=
  sideCutIds .left C

abbrev rightCutIds {X Y : Type*} (C : List (GenGate (X ⊕ Y))) : Finset ℕ :=
  sideCutIds .right C

theorem innerCutIds_lt {X Y : Type*} (target : WireSide) (C : List (GenGate (X ⊕ Y))) :
    ∀ q ∈ innerCutIds target C, q < C.length := by
  induction C with
  | nil =>
    intro q hq
    simp [innerCutIds] at hq
  | cons g gs ih =>
    intro q hq
    dsimp only [innerCutIds] at hq
    split_ifs at hq with hMix
    · cases g with
      | const _ => exact Nat.lt_trans (ih q hq) (Nat.lt_succ_self _)
      | var _ => exact Nat.lt_trans (ih q hq) (Nat.lt_succ_self _)
      | not i =>
        rcases Finset.mem_union.mp hq with hp | ha
        · exact Nat.lt_trans (ih q hp) (Nat.lt_succ_self _)
        · split_ifs at ha with hc
          · simp only [Finset.mem_singleton] at ha; simp; omega
          · simp at ha
      | and i j =>
        rcases Finset.mem_union.mp hq with h1 | h2
        · rcases Finset.mem_union.mp h1 with hp | ha
          · exact Nat.lt_trans (ih q hp) (Nat.lt_succ_self _)
          · split_ifs at ha with hc
            · simp only [Finset.mem_singleton] at ha; simp; omega
            · simp at ha
        · split_ifs at h2 with hc
          · simp only [Finset.mem_singleton] at h2; simp; omega
          · simp at h2
      | or i j =>
        rcases Finset.mem_union.mp hq with h1 | h2
        · rcases Finset.mem_union.mp h1 with hp | ha
          · exact Nat.lt_trans (ih q hp) (Nat.lt_succ_self _)
          · split_ifs at ha with hc
            · simp only [Finset.mem_singleton] at ha; simp; omega
            · simp at ha
        · split_ifs at h2 with hc
          · simp only [Finset.mem_singleton] at h2; simp; omega
          · simp at h2
    · exact Nat.lt_trans (ih q hq) (Nat.lt_succ_self _)

theorem sideCutIds_lt {X Y : Type*} (target : WireSide) (C : List (GenGate (X ⊕ Y))) :
    ∀ q ∈ sideCutIds target C, q < C.length := by
  cases C with
  | nil => intro q hq; simp [sideCutIds] at hq
  | cons g gs =>
    intro q hq
    dsimp only [sideCutIds] at hq
    split_ifs at hq
    · rcases Finset.mem_insert.mp hq with rfl | hi
      · simp
      · exact innerCutIds_lt target (g :: gs) q hi
    · exact innerCutIds_lt target (g :: gs) q hq

theorem sideCutIds_card_le {X Y : Type*} (target : WireSide) (C : List (GenGate (X ⊕ Y))) :
    (sideCutIds target C).card ≤ C.length := by
  have hSub : sideCutIds target C ⊆ Finset.range C.length := fun q hq =>
    Finset.mem_range.mpr (sideCutIds_lt target C q hq)
  calc
    (sideCutIds target C).card ≤ (Finset.range C.length).card := Finset.card_le_card hSub
    _ = C.length := Finset.card_range C.length

theorem innerCutIds_mono {X Y : Type*} (target : WireSide)
    (g : GenGate (X ⊕ Y)) (gs : List (GenGate (X ⊕ Y))) :
    innerCutIds target gs ⊆ innerCutIds target (g :: gs) := by
  dsimp only [innerCutIds]
  split_ifs
  · cases g <;> intro q hq <;> simp [hq]
  · exact Finset.Subset.refl _

/-- Reconstruct every `.mixed` wire value in `C` purely from boundary oracle tables
    `sigL : ℕ → Bool` and `sigR : ℕ → Bool` (zero direct access to `X` or `Y`!). -/
def cutBottomEval {X Y : Type*} (sigL sigR : ℕ → Bool) :
    List (GenGate (X ⊕ Y)) → ℕ → Bool
  | [], _ => false
  | g :: gs, q =>
    if q = gs.length then
      match gateSide g (wireSideList gs) with
      | .left => sigL q
      | .right => sigR q
      | .mixed =>
        let prev := cutBottomEval sigL sigR gs
        match g with
        | .const b => b
        | .var _ => false
        | .not i => !(if i < gs.length then prev (gs.length - 1 - i) else false)
        | .and i j =>
          (if i < gs.length then prev (gs.length - 1 - i) else false) &&
          (if j < gs.length then prev (gs.length - 1 - j) else false)
        | .or i j =>
          (if i < gs.length then prev (gs.length - 1 - i) else false) ||
          (if j < gs.length then prev (gs.length - 1 - j) else false)
    else
      cutBottomEval sigL sigR gs q

private lemma innerCutIds_lt_prev {X Y : Type*} (target : WireSide)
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

theorem cutBottomEval_of_left {X Y : Type*} (sigL sigR : ℕ → Bool) :
    ∀ (C : List (GenGate (X ⊕ Y))) q, q < C.length →
      bottomSide C q = .left → cutBottomEval sigL sigR C q = sigL q
  | [], _, hq, _ => by simp at hq
  | g :: gs, q, hq, hSide => by
    by_cases hTop : q = gs.length
    · subst hTop
      have hGS : gateSide g (wireSideList gs) = .left := by
        simpa [bottomSide] using hSide
      simp [cutBottomEval, hGS]
    · have hLt : q < gs.length := by simp at hq; omega
      have hSide' : bottomSide gs q = .left := by
        simpa [bottomSide, hTop] using hSide
      simpa [cutBottomEval, hTop] using cutBottomEval_of_left sigL sigR gs q hLt hSide'

theorem cutBottomEval_of_right {X Y : Type*} (sigL sigR : ℕ → Bool) :
    ∀ (C : List (GenGate (X ⊕ Y))) q, q < C.length →
      bottomSide C q = .right → cutBottomEval sigL sigR C q = sigR q
  | [], _, hq, _ => by simp at hq
  | g :: gs, q, hq, hSide => by
    by_cases hTop : q = gs.length
    · subst hTop
      have hGS : gateSide g (wireSideList gs) = .right := by
        simpa [bottomSide] using hSide
      simp [cutBottomEval, hGS]
    · have hLt : q < gs.length := by simp at hq; omega
      have hSide' : bottomSide gs q = .right := by
        simpa [bottomSide, hTop] using hSide
      simpa [cutBottomEval, hTop] using cutBottomEval_of_right sigL sigR gs q hLt hSide'

lemma list_getD_of_length_le {γ : Type*} (l : List γ) (d : γ) :
    ∀ i, l.length ≤ i → l.getD i d = d := by
  induction l with
  | nil => intro i _; rfl
  | cons a t ih =>
    intro i hi
    cases i with
    | zero => simp at hi
    | succ j => exact ih j (by simp at hi; omega)

private lemma evalPrefix_getD_eq_ite_bottom {α : Type*} (C : List (GenGate α))
    (ρ : α → Bool) (i : ℕ) :
    (GenDAG.evalPrefix ρ C).getD i false =
      if i < C.length then bottomWire C (C.length - 1 - i) ρ else false := by
  by_cases hi : i < C.length
  · rw [if_pos hi, bottomWire_eq_evalPrefix_getD C ρ i hi]
  · rw [if_neg hi]
    exact list_getD_of_length_le _ false i (by simp; omega)

private lemma cutBottomEval_agrees_mixed {X Y : Type*}
    (C : List (GenGate (X ⊕ Y))) (u : X → Bool) (v : Y → Bool)
    (sigL sigR : ℕ → Bool)
    (hSigL : ∀ q ∈ innerCutIds .left C, sigL q = bottomWire C q (Sum.elim u v))
    (hSigR : ∀ q ∈ innerCutIds .right C, sigR q = bottomWire C q (Sum.elim u v)) :
    ∀ q < C.length,
      bottomSide C q = .mixed →
      cutBottomEval sigL sigR C q = bottomWire C q (Sum.elim u v) := by
  induction C with
  | nil =>
    intro q hq _
    simp at hq
  | cons g gs ih =>
    intro q hq hMix
    have hSigLPrev : ∀ q' ∈ innerCutIds .left gs,
        sigL q' = bottomWire gs q' (Sum.elim u v) := fun q' hq' => by
      have hSub := innerCutIds_mono .left g gs hq'
      have hLt := innerCutIds_lt .left gs q' hq'
      rw [hSigL q' hSub, bottomWire_lt_cons g gs q' hLt]
    have hSigRPrev : ∀ q' ∈ innerCutIds .right gs,
        sigR q' = bottomWire gs q' (Sum.elim u v) := fun q' hq' => by
      have hSub := innerCutIds_mono .right g gs hq'
      have hLt := innerCutIds_lt .right gs q' hq'
      rw [hSigR q' hSub, bottomWire_lt_cons g gs q' hLt]
    by_cases hTop : q = gs.length
    · subst hTop
      have hGS : gateSide g (wireSideList gs) = .mixed := by
        simpa [bottomSide] using hMix
      dsimp only [cutBottomEval, bottomWire]
      rw [if_pos rfl, if_pos rfl, hGS]
      dsimp only
      have hChild : ∀ i, i < gs.length →
          (i = i) → True := fun _ _ _ => trivial
      have evalChild : ∀ i,
          (i < gs.length → (wireSideList gs).getD i .left = .left →
            gs.length - 1 - i ∈ innerCutIds .left (g :: gs)) →
          (i < gs.length → (wireSideList gs).getD i .left = .right →
            gs.length - 1 - i ∈ innerCutIds .right (g :: gs)) →
          (if i < gs.length then cutBottomEval sigL sigR gs (gs.length - 1 - i) else false) =
          (GenDAG.evalPrefix (Sum.elim u v) gs).getD i false := by
        intro i hInL hInR
        rw [evalPrefix_getD_eq_ite_bottom]
        by_cases hi : i < gs.length
        · rw [if_pos hi, if_pos hi]
          have hqLt : gs.length - 1 - i < gs.length := by omega
          cases hSi : (wireSideList gs).getD i .left with
          | left =>
            have hSide : bottomSide gs (gs.length - 1 - i) = .left := by
              rw [bottomSide_eq_wireSideList_getD _ i hi]; exact hSi
            rw [cutBottomEval_of_left sigL sigR gs _ hqLt hSide]
            rw [hSigL _ (hInL hi hSi), bottomWire_lt_cons g gs _ hqLt]
          | right =>
            have hSide : bottomSide gs (gs.length - 1 - i) = .right := by
              rw [bottomSide_eq_wireSideList_getD _ i hi]; exact hSi
            rw [cutBottomEval_of_right sigL sigR gs _ hqLt hSide]
            rw [hSigR _ (hInR hi hSi), bottomWire_lt_cons g gs _ hqLt]
          | mixed =>
            have hSide : bottomSide gs (gs.length - 1 - i) = .mixed := by
              rw [bottomSide_eq_wireSideList_getD _ i hi]; exact hSi
            exact ih hSigLPrev hSigRPrev (gs.length - 1 - i) hqLt hSide
        · simp [hi]
      cases g with
      | const b => rfl
      | var z =>
        cases z <;> simp [gateSide] at hGS
      | not i =>
        have hEq := evalChild i
          (fun hi hL => by
            simp only [innerCutIds, hGS, ↓reduceIte]
            refine Finset.mem_union.mpr (Or.inr ?_)
            rw [if_pos ⟨hi, hL⟩]
            exact Finset.mem_singleton_self _)
          (fun hi hR => by
            simp only [innerCutIds, hGS, ↓reduceIte]
            refine Finset.mem_union.mpr (Or.inr ?_)
            rw [if_pos ⟨hi, hR⟩]
            exact Finset.mem_singleton_self _)
        simp only [GenDAG.evalPrefix, List.headD_cons]
        rw [hEq]
      | and i j =>
        have hEqI := evalChild i
          (fun hi hL => by
            simp only [innerCutIds, hGS, ↓reduceIte]
            refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ?_)))
            rw [if_pos ⟨hi, hL⟩]
            exact Finset.mem_singleton_self _)
          (fun hi hR => by
            simp only [innerCutIds, hGS, ↓reduceIte]
            refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ?_)))
            rw [if_pos ⟨hi, hR⟩]
            exact Finset.mem_singleton_self _)
        have hEqJ := evalChild j
          (fun hj hL => by
            simp only [innerCutIds, hGS, ↓reduceIte]
            refine Finset.mem_union.mpr (Or.inr ?_)
            rw [if_pos ⟨hj, hL⟩]
            exact Finset.mem_singleton_self _)
          (fun hj hR => by
            simp only [innerCutIds, hGS, ↓reduceIte]
            refine Finset.mem_union.mpr (Or.inr ?_)
            rw [if_pos ⟨hj, hR⟩]
            exact Finset.mem_singleton_self _)
        simp only [GenDAG.evalPrefix, List.headD_cons]
        rw [hEqI, hEqJ]
      | or i j =>
        have hEqI := evalChild i
          (fun hi hL => by
            simp only [innerCutIds, hGS, ↓reduceIte]
            refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ?_)))
            rw [if_pos ⟨hi, hL⟩]
            exact Finset.mem_singleton_self _)
          (fun hi hR => by
            simp only [innerCutIds, hGS, ↓reduceIte]
            refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ?_)))
            rw [if_pos ⟨hi, hR⟩]
            exact Finset.mem_singleton_self _)
        have hEqJ := evalChild j
          (fun hj hL => by
            simp only [innerCutIds, hGS, ↓reduceIte]
            refine Finset.mem_union.mpr (Or.inr ?_)
            rw [if_pos ⟨hj, hL⟩]
            exact Finset.mem_singleton_self _)
          (fun hj hR => by
            simp only [innerCutIds, hGS, ↓reduceIte]
            refine Finset.mem_union.mpr (Or.inr ?_)
            rw [if_pos ⟨hj, hR⟩]
            exact Finset.mem_singleton_self _)
        simp only [GenDAG.evalPrefix, List.headD_cons]
        rw [hEqI, hEqJ]
    · have hLt : q < gs.length := by simp at hq; omega
      have hMix' : bottomSide gs q = .mixed := by
        simpa [bottomSide, hTop] using hMix
      rw [cutBottomEval, if_neg hTop, bottomWire_lt_cons g gs q hLt]
      exact ih hSigLPrev hSigRPrev q hLt hMix'

/-- Evaluate the output (`k = 0`) wire of `C` solely from boundary maps `sigL` and `sigR`. -/
def cutTopEval {X Y : Type*} (C : List (GenGate (X ⊕ Y))) (sigL sigR : ℕ → Bool) : Bool :=
  match C with
  | [] => false
  | g :: gs =>
    match gateSide g (wireSideList gs) with
    | .left => sigL gs.length
    | .right => sigR gs.length
    | .mixed => cutBottomEval sigL sigR (g :: gs) gs.length

/-- Left-side boundary vector evaluated ONLY at `u : X → Bool` (fixing dummy right input `false`). -/
def leftCutSig {X Y : Type*} (C : List (GenGate (X ⊕ Y))) (u : X → Bool) :
    ↥(leftCutIds C) → Bool :=
  fun q => bottomWire C q.1 (Sum.elim u (fun _ => false))

/-- Right-side boundary vector evaluated ONLY at `v : Y → Bool` (fixing dummy left input `false`). -/
def rightCutSig {X Y : Type*} (C : List (GenGate (X ⊕ Y))) (v : Y → Bool) :
    ↥(rightCutIds C) → Bool :=
  fun q => bottomWire C q.1 (Sum.elim (fun _ => false) v)

private def extendCutSig (S : Finset ℕ) (f : ↥S → Bool) : ℕ → Bool :=
  fun q => if h : q ∈ S then f ⟨q, h⟩ else false

private lemma innerCutIds_subset_sideCutIds {X Y : Type*} (target : WireSide)
    (C : List (GenGate (X ⊕ Y))) : innerCutIds target C ⊆ sideCutIds target C := by
  cases C with
  | nil => exact Finset.Subset.refl _
  | cons g gs =>
    dsimp only [sideCutIds]
    split_ifs
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.refl _

private lemma sideCutIds_bottomSide {X Y : Type*} (target : WireSide)
    (C : List (GenGate (X ⊕ Y))) :
    ∀ q ∈ sideCutIds target C, bottomSide C q = target := by
  have hInner : ∀ C' : List (GenGate (X ⊕ Y)),
      ∀ q ∈ innerCutIds target C', bottomSide C' q = target := by
    intro C'
    induction C' with
    | nil => intro q hq; simp [innerCutIds] at hq
    | cons g gs ih =>
      intro q hq
      have hLtPrev := innerCutIds_lt_prev target g gs q hq
      rw [bottomSide_lt_cons g gs q hLtPrev]
      dsimp only [innerCutIds] at hq
      split_ifs at hq with hMix
      · have handleAdd : ∀ i,
            q ∈ (if i < gs.length ∧ (wireSideList gs).getD i .left = target
              then ({gs.length - 1 - i} : Finset ℕ) else ∅) →
            bottomSide gs q = target := by
          intro i hi
          by_cases hc : i < gs.length ∧ (wireSideList gs).getD i .left = target
          · rw [if_pos hc] at hi
            simp only [Finset.mem_singleton] at hi
            subst hi
            rw [bottomSide_eq_wireSideList_getD _ i hc.1]
            exact hc.2
          · rw [if_neg hc] at hi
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

/-- **Exact Bipartite Gate-Boundary Cut Factorization (Angle 1 Core Theorem):**
    For EVERY unrestricted `{AND, OR, NOT}` DAG `C` with arbitrary internal sharing and
    unlimited `NOT` gates, `GenDAG.wireFn C 0 (Sum.elim u v)` factors identically through
    `(leftCutSig C u, rightCutSig C v)` (`(leftCutIds C).card + (rightCutIds C).card` bits). -/
theorem dag_bipartite_border_factorization {X Y : Type*} (C : List (GenGate (X ⊕ Y)))
    (u : X → Bool) (v : Y → Bool) :
    GenDAG.wireFn C 0 (Sum.elim u v) =
      cutTopEval C (extendCutSig (leftCutIds C) (leftCutSig C u))
                   (extendCutSig (rightCutIds C) (rightCutSig C v)) := by
  have hL : ∀ q ∈ innerCutIds .left C,
      extendCutSig (leftCutIds C) (leftCutSig C u) q = bottomWire C q (Sum.elim u v) := by
    intro q hq
    have hMem : q ∈ leftCutIds C := innerCutIds_subset_sideCutIds .left C hq
    have hLt := sideCutIds_lt .left C q hMem
    have hSide := sideCutIds_bottomSide .left C q hMem
    simp only [extendCutSig, dif_pos hMem, leftCutSig]
    exact bottomWire_left_indep_right C q hLt hSide u (fun _ => false) v
  have hR : ∀ q ∈ innerCutIds .right C,
      extendCutSig (rightCutIds C) (rightCutSig C v) q = bottomWire C q (Sum.elim u v) := by
    intro q hq
    have hMem : q ∈ rightCutIds C := innerCutIds_subset_sideCutIds .right C hq
    have hLt := sideCutIds_lt .right C q hMem
    have hSide := sideCutIds_bottomSide .right C q hMem
    simp only [extendCutSig, dif_pos hMem, rightCutSig]
    exact bottomWire_right_indep_left C q hLt hSide (fun _ => false) u v
  cases C with
  | nil => rfl
  | cons g gs =>
    have hWireTop : GenDAG.wireFn (g :: gs) 0 (Sum.elim u v) =
        bottomWire (g :: gs) gs.length (Sum.elim u v) := by
      have h0 : 0 < (g :: gs).length := Nat.succ_pos _
      have hId : (g :: gs).length - 1 - 0 = gs.length := by simp
      rw [← hId, bottomWire_eq_evalPrefix_getD _ _ 0 h0]
      rfl
    rw [hWireTop]
    dsimp only [cutTopEval]
    cases hGS : gateSide g (wireSideList gs) with
    | left =>
      have hMem : gs.length ∈ leftCutIds (g :: gs) := by
        dsimp [leftCutIds, sideCutIds]
        rw [if_pos hGS]
        exact Finset.mem_insert_self _ _
      have hSide : bottomSide (g :: gs) gs.length = .left := by
        simp [bottomSide, hGS]
      simp only [extendCutSig, dif_pos hMem, leftCutSig]
      exact (bottomWire_left_indep_right (g :: gs) gs.length (by simp) hSide u (fun _ => false) v).symm
    | right =>
      have hMem : gs.length ∈ rightCutIds (g :: gs) := by
        dsimp [rightCutIds, sideCutIds]
        rw [if_pos hGS]
        exact Finset.mem_insert_self _ _
      have hSide : bottomSide (g :: gs) gs.length = .right := by
        simp [bottomSide, hGS]
      simp only [extendCutSig, dif_pos hMem, rightCutSig]
      exact (bottomWire_right_indep_left (g :: gs) gs.length (by simp) hSide (fun _ => false) u v).symm
    | mixed =>
      have hSide : bottomSide (g :: gs) gs.length = .mixed := by
        simp [bottomSide, hGS]
      exact (cutBottomEval_agrees_mixed (g :: gs) u v _ _ hL hR gs.length (by simp) hSide).symm

end BipartiteGateBoundary

section PermutationAndNotInvariance

/-- Number of distinct truth-table rows `(v ↦ f (Sum.elim u v))` across cut `X | Y`. -/
noncomputable def rowDiversity {X Y : Type*} [Fintype X] [Fintype Y]
    (f : (X ⊕ Y → Bool) → Bool) : ℕ := by
  classical
  exact (Finset.univ.image (fun u : X → Bool => fun v : Y → Bool => f (Sum.elim u v))).card

/-- **Unlimited-`NOT` Invariance (`μ(¬f) = μ(f)`):**
    Complementing the output swaps `0 ↔ 1` per row without changing distinct-row cardinality. -/
theorem rowDiversity_not_eq {X Y : Type*} [Fintype X] [Fintype Y]
    (f : (X ⊕ Y → Bool) → Bool) :
    rowDiversity (fun ρ => !(f ρ)) = rowDiversity f := by
  classical
  unfold rowDiversity
  let flip : ((Y → Bool) → Bool) → ((Y → Bool) → Bool) := fun r v => !(r v)
  have hInj : Function.Injective flip := by
    intro r₁ r₂ h
    ext v
    have hv := congrFun h v
    simpa [flip] using hv
  have hImg : Finset.univ.image (fun u : X → Bool => fun v : Y → Bool => !(f (Sum.elim u v))) =
      (Finset.univ.image (fun u : X → Bool => fun v : Y → Bool => f (Sum.elim u v))).image flip := by
    ext r
    simp [flip, Finset.mem_image]
  rw [hImg, Finset.card_image_of_injective _ hInj]

/-- **Row-Diversity Cut Bound:** Any `{AND, OR, NOT}` DAG `C` computing `f` satisfies
    `rowDiversity f ≤ 2 ^ (leftCutIds C).card` (independent of `NOT`s and internal depth). -/
theorem dag_rowDiversity_le_two_pow_leftCut {X Y : Type*} [Fintype X] [Fintype Y]
    (C : List (GenGate (X ⊕ Y))) (f : (X ⊕ Y → Bool) → Bool)
    (hComp : GenDAG.wireFn C 0 = f) :
    rowDiversity f ≤ 2 ^ (leftCutIds C).card := by
  classical
  unfold rowDiversity
  let decode : (↥(leftCutIds C) → Bool) → ((Y → Bool) → Bool) := fun sL v =>
    cutTopEval C (extendCutSig (leftCutIds C) sL) (extendCutSig (rightCutIds C) (rightCutSig C v))
  have hSub :
      Finset.univ.image (fun u : X → Bool => fun v : Y → Bool => f (Sum.elim u v)) ⊆
        Finset.univ.image decode := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨u, _, rfl⟩
    refine Finset.mem_image.mpr ⟨leftCutSig C u, Finset.mem_univ _, ?_⟩
    ext v
    have hf := congrFun hComp (Sum.elim u v)
    dsimp [decode]
    rw [← hf, dag_bipartite_border_factorization]
  calc
    (Finset.univ.image (fun u : X → Bool => fun v : Y → Bool => f (Sum.elim u v))).card
        ≤ (Finset.univ.image decode).card := Finset.card_le_card hSub
    _ ≤ (Finset.univ : Finset (↥(leftCutIds C) → Bool)).card := Finset.card_image_le
    _ = 2 ^ (leftCutIds C).card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool]

/-- **Adversarial Permutation-Invariant Cut Lower Bound:**
    Under ANY wire permutation `σ : α ≃ X ⊕ Y` chosen by an unrestricted `P/poly` circuit,
    every DAG `C : List (GenGate α)` computing `f` still faces the border bottleneck
    `rowDiversity (f ∘ σ.symm) ≤ 2 ^ (leftCutIds (GenDAG.relabel σ C)).card`. -/
theorem perm_invariant_cut_lower_bound {α X Y : Type*} [Fintype X] [Fintype Y]
    (σ : α ≃ X ⊕ Y) (C : List (GenGate α)) (f : (α → Bool) → Bool)
    (hComp : GenDAG.wireFn C 0 = f) :
    rowDiversity (fun ρ : (X ⊕ Y) → Bool => f (fun a => ρ (σ a))) ≤
      2 ^ (leftCutIds (GenDAG.relabel σ C)).card := by
  have hComp' : GenDAG.wireFn (GenDAG.relabel σ C) 0 = fun ρ => f (fun a => ρ (σ a)) := by
    ext ρ
    rw [genDAG_relabel_wireFn, hComp]
  exact dag_rowDiversity_le_two_pow_leftCut (GenDAG.relabel σ C) _ hComp'

end PermutationAndNotInvariance

section PrefixSuffixTopologicalCut

/-- Collect all wire indices inside a prefix sub-DAG `C_bot` that cross the cut into `C_top`. -/
def dagPrefixCutIds {α : Type*} : List (GenGate α) → Finset ℕ
  | [] => ∅
  | g :: gs =>
    let prev := dagPrefixCutIds gs
    let d := gs.length
    let cross (i : ℕ) : Finset ℕ := if d ≤ i then {i - d} else ∅
    match g with
    | .const _ => prev
    | .var _ => prev
    | .not i => prev ∪ cross i
    | .and i j => prev ∪ cross i ∪ cross j
    | .or i j => prev ∪ cross i ∪ cross j

/-- Evaluate the suffix `C_top` using only a cut-wire oracle `cutEnv : ℕ → Bool`
    for all references `i ≥ gs.length` reaching across into `C_bot`. -/
def suffixCutEval {α : Type*} (ρ : α → Bool) (cutEnv : ℕ → Bool) :
    List (GenGate α) → List Bool
  | [] => []
  | g :: gs =>
    let prev := suffixCutEval ρ cutEnv gs
    let rd (i : ℕ) : Bool := if i < gs.length then prev.getD i false else cutEnv (i - gs.length)
    let out := match g with
      | .const b => b
      | .var x => ρ x
      | .not i => !(rd i)
      | .and i j => rd i && rd j
      | .or i j => rd i || rd j
    out :: prev

@[simp]
theorem suffixCutEval_length {α : Type*} (ρ : α → Bool) (cutEnv : ℕ → Bool)
    (C_top : List (GenGate α)) :
    (suffixCutEval ρ cutEnv C_top).length = C_top.length := by
  induction C_top with
  | nil => rfl
  | cons g gs ih => simp [suffixCutEval, ih]

private lemma append_evalPrefix_split {α : Type*} (ρ : α → Bool)
    (C_top C_bot : List (GenGate α)) :
    (GenDAG.evalPrefix ρ (C_top ++ C_bot)).drop C_top.length =
      GenDAG.evalPrefix ρ C_bot := by
  induction C_top with
  | nil => rfl
  | cons g gs ih =>
    simp [GenDAG.evalPrefix, ih]

private lemma evalPrefix_append_getD {α : Type*} (ρ : α → Bool) :
    ∀ (C_top C_bot : List (GenGate α)) (i : ℕ),
      (GenDAG.evalPrefix ρ (C_top ++ C_bot)).getD i false =
        if i < C_top.length then
          ((GenDAG.evalPrefix ρ (C_top ++ C_bot)).take C_top.length).getD i false
        else
          (GenDAG.evalPrefix ρ C_bot).getD (i - C_top.length) false
  | [], _, i => by simp
  | g :: gs, C_bot, 0 => by simp [GenDAG.evalPrefix]
  | g :: gs, C_bot, i + 1 => by
    have ih := evalPrefix_append_getD ρ gs C_bot i
    simp [GenDAG.evalPrefix]
    exact ih

/-- **Topological Gate-Cut Transfer Theorem (`C = C_top ++ C_bot`):**
    Splitting ANY unrestricted `{AND, OR, NOT}` DAG `C` across a topological cut `C_top ++ C_bot`
    completely determines `C_top` via `suffixCutEval` reading ONLY the wires in `dagPrefixCutIds C_top`
    (regardless of `NOT`s inside `C_bot` or `C_top`). -/
theorem dag_prefix_suffix_transfer {α : Type*} (C_top C_bot : List (GenGate α))
    (ρ : α → Bool) (cutEnv : ℕ → Bool)
    (hAgree : ∀ q ∈ dagPrefixCutIds C_top,
      cutEnv q = (GenDAG.evalPrefix ρ C_bot).getD q false) :
    (GenDAG.evalPrefix ρ (C_top ++ C_bot)).take C_top.length =
      suffixCutEval ρ cutEnv C_top := by
  induction C_top with
  | nil => rfl
  | cons g gs ih =>
    have hPrev : (GenDAG.evalPrefix ρ (gs ++ C_bot)).take gs.length =
        suffixCutEval ρ cutEnv gs :=
      ih (fun q hq => hAgree q (by
        dsimp only [dagPrefixCutIds]
        cases g <;> simp [hq]))
    have hRd : ∀ i, (gs.length ≤ i → i - gs.length ∈ dagPrefixCutIds (g :: gs)) →
        (GenDAG.evalPrefix ρ (gs ++ C_bot)).getD i false =
          if i < gs.length then (suffixCutEval ρ cutEnv gs).getD i false
          else cutEnv (i - gs.length) := by
      intro i hiCross
      rw [evalPrefix_append_getD]
      by_cases hi : i < gs.length
      · simp only [hi, ↓reduceIte, hPrev]
      · simp only [hi, ↓reduceIte]
        have hGe : gs.length ≤ i := Nat.le_of_not_lt hi
        exact (hAgree (i - gs.length) (hiCross hGe)).symm
    cases g with
    | const b =>
      simp only [List.cons_append, GenDAG.evalPrefix, List.length_cons, List.take_succ_cons,
        suffixCutEval, hPrev]
    | var x =>
      simp only [List.cons_append, GenDAG.evalPrefix, List.length_cons, List.take_succ_cons,
        suffixCutEval, hPrev]
    | not i =>
      have hi := hRd i (fun hGe => by simp [dagPrefixCutIds, hGe])
      simp only [List.cons_append, GenDAG.evalPrefix, List.length_cons, List.take_succ_cons,
        suffixCutEval, hPrev, hi]
    | and i j =>
      have hi := hRd i (fun hGe => by simp [dagPrefixCutIds, hGe])
      have hj := hRd j (fun hGe => by simp [dagPrefixCutIds, hGe])
      simp only [List.cons_append, GenDAG.evalPrefix, List.length_cons, List.take_succ_cons,
        suffixCutEval, hPrev, hi, hj]
    | or i j =>
      have hi := hRd i (fun hGe => by simp [dagPrefixCutIds, hGe])
      have hj := hRd j (fun hGe => by simp [dagPrefixCutIds, hGe])
      simp only [List.cons_append, GenDAG.evalPrefix, List.length_cons, List.take_succ_cons,
        suffixCutEval, hPrev, hi, hj]

end PrefixSuffixTopologicalCut

section GateFaninAccounting

/-- Fan-in count of a single `GenGate` (`const`/`var` = 0, `not` = 1, `and`/`or` = 2). -/
def GenGate.faninCount {α : Type*} : GenGate α → ℕ
  | .const _ => 0
  | .var _ => 0
  | .not _ => 1
  | .and _ _ => 2
  | .or _ _ => 2

/-- Total number of wire references across all gates in any `GenDAG` is at most `2 * C.length`. -/
theorem dag_total_wire_references_le {α : Type*} (C : List (GenGate α)) :
    (C.map GenGate.faninCount).sum ≤ 2 * C.length := by
  induction C with
  | nil => simp
  | cons g gs ih =>
    cases g <;> simp [GenGate.faninCount] <;> omega

end GateFaninAccounting

end PVsNpLab
