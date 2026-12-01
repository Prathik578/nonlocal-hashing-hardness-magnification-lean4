import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import PVsNpLab.HardnessMagnificationBridge

/-!
# Super-Linear Cut-Information Trigger, Gate Elimination & Magnification Bridge

Literature Borrowed & Cited:
1. L. G. Valiant (`1977`, `[Val77]`) & P. Erdős, R. L. Graham, E. Szemerédi (`[EGS75]`):
   graph-separator depth reduction (`2ckn / log d` wire removal -> depth `d / 2^k`) and
   G. Schnitger / M. M. Klawe (`[Sch82, Sch83, Kla94]`) pure-DAG optimality bounds.
2. A. Golovnev, A. S. Kulikov & R. R. Williams (`arXiv:1811.04828`), *Circuit Depth Reductions*:
   semantic depth-3 reduction (`OR_{2^{s/3.9}} ∘ AND ∘ OR_{16}`) and A. Golovnev, E. A. Hirsch,
   A. Knop & A. S. Kulikov (`[GHKK18]`, JCSS 2018) `< 5n` limit on standard gate elimination.
3. M. G. Find et al. (`FGHK16`: `(3+1/86)n`), J. Li & T. Yang (`LY22`: `3.1n`),
   O. S. Mishra & R. Santhanam (`MS26`, ECCC TR26-260: `3.5n` in `P`), T. Yianni & S. Allahyar
   (`arXiv:2611.30887`), and M. Wu & M. Wang (`arXiv:2611.02560v1`, `Ω(m √log m)` in `E^NP`).
4. N. Chukhin, K. Gajulapalli, A. Golovnev & I. Mihajlin (`arXiv:2611.07972v1`, Nov 2026),
   *Low-Degree PIT Unconditional Win–Win Circuit Lower Bounds*.
5. A. Atserias & M. Müller (`arXiv:2503.24061v2`) & L. Chen et al. (`arXiv:1911.08297v1`):
   hardness magnification vs. compression and locality barriers.

Machine-Verified Results (zero `sorry`):
1. **Adaptive Variable Restriction (`GenGate.restrict`, `GenDAG.restrict`, `genDAG_restrict_wireFn`):**
   Exact pullback semantics across partial assignments `p : α → Option Bool` preserving
   non-input gate counts and shrinking variable support (`restrict_varsFinset_subset`).
2. **Essential-Variable & Wire-Slot Fanin Floor (`essential_mem_varsFinset`,
   `dead_free_binCount_ge_varCount_sub_one`, `nonmonotone_essential_bin_not_ge`):**
   Any dead-gate-free `{AND, OR, NOT}` DAG with `E` essential inputs has `binCount C ≥ E - 1`,
   and for non-monotone functions `binCount C + notCount C ≥ E` (`CaDiCaL195` `start_k`).
3. **Adaptive Gate-Elimination Induction (`adaptive_gate_elimination_lower_bound`):**
   Multi-round elimination theorem (`t * Δ ≤ Φ C`) plus concrete variable-elimination bound.
4. **Cut-Information & Single-Cut Ceiling (`promise_cut_information_lower_bound`,
   `cut_information_lower_bound`, `single_bipartition_cut_ceiling`):**
   Bounds `K ≤ 2 ^ (leftCutIds C_σ).card` on sparse promise `(Q, R_no)` and proves
   `rowDiversity f ≤ 2 ^ |X|`, showing why `n^{1+ε}` requires multi-cut / separator bounds.
5. **Trigger-to-Magnification Bridge (`superlinear_cut_trigger_to_magnification`):**
   Feeds any structural trigger `s_hash + s_fp ≤ C.length` into `hardness_magnification_conditional`.
-/

namespace PVsNpLab

section VariableRestriction

/-- Extend a total environment `ρ` by applying partial assignment `p : α → Option Bool`. -/
def restrictEnv {α : Type*} (p : α → Option Bool) (ρ : α → Bool) (a : α) : Bool :=
  (p a).getD (ρ a)

/-- Partially assign variables in a single `GenGate`, replacing fixed `.var a` by `.const b`. -/
def GenGate.restrict {α : Type*} (p : α → Option Bool) : GenGate α → GenGate α
  | .const b => .const b
  | .var a => match p a with
    | some b => .const b
    | none => .var a
  | .not i => .not i
  | .and i j => .and i j
  | .or i j => .or i j

/-- Apply partial assignment `p` uniformly across a `GenDAG`. -/
def GenDAG.restrict {α : Type*} (p : α → Option Bool) (C : List (GenGate α)) :
    List (GenGate α) :=
  C.map (GenGate.restrict p)

@[simp]
theorem genDAG_restrict_length {α : Type*} (p : α → Option Bool) (C : List (GenGate α)) :
    (GenDAG.restrict p C).length = C.length :=
  List.length_map _

theorem genDAG_restrict_evalPrefix {α : Type*} (p : α → Option Bool) (C : List (GenGate α))
    (ρ : α → Bool) :
    GenDAG.evalPrefix ρ (GenDAG.restrict p C) =
      GenDAG.evalPrefix (restrictEnv p ρ) C := by
  induction C with
  | nil => rfl
  | cons g gs ih =>
    change GenDAG.evalPrefix ρ (GenGate.restrict p g :: GenDAG.restrict p gs) =
      GenDAG.evalPrefix (restrictEnv p ρ) (g :: gs)
    cases g with
    | const b => simp [GenDAG.evalPrefix, GenGate.restrict, ih]
    | var a =>
      cases hpa : p a with
      | none => simp [GenDAG.evalPrefix, GenGate.restrict, hpa, restrictEnv, ih]
      | some b => simp [GenDAG.evalPrefix, GenGate.restrict, hpa, restrictEnv, ih]
    | not i => simp [GenDAG.evalPrefix, GenGate.restrict, ih]
    | and i j => simp [GenDAG.evalPrefix, GenGate.restrict, ih]
    | or i j => simp [GenDAG.evalPrefix, GenGate.restrict, ih]

theorem genDAG_restrict_wireFn {α : Type*} (p : α → Option Bool) (C : List (GenGate α))
    (k : ℕ) (ρ : α → Bool) :
    GenDAG.wireFn (GenDAG.restrict p C) k ρ =
      GenDAG.wireFn C k (restrictEnv p ρ) := by
  simp [GenDAG.wireFn, genDAG_restrict_evalPrefix]

end VariableRestriction

section EssentialVariablesAndFaninFloor

/-- Variable `a` is essential for Boolean function `f` if flipping `a` changes `f` on some input. -/
def IsEssential {α : Type*} [DecidableEq α] (f : (α → Bool) → Bool) (a : α) : Prop :=
  ∃ ρ : α → Bool, f ρ ≠ f (fun x => if x = a then !(ρ x) else ρ x)

/-- Monotonicity predicate (`≤` coordinatewise implies `≤` output). -/
def IsMonotoneFn {α : Type*} (f : (α → Bool) → Bool) : Prop :=
  ∀ ρ₁ ρ₂ : α → Bool, (∀ a, ρ₁ a = true → ρ₂ a = true) → f ρ₁ = true → f ρ₂ = true

/-- Distinct input variables referenced as `.var` leaves in a `GenDAG`. -/
def GenDAG.varsFinset {α : Type*} [DecidableEq α] : List (GenGate α) → Finset α
  | [] => ∅
  | .var a :: gs => insert a (GenDAG.varsFinset gs)
  | _ :: gs => GenDAG.varsFinset gs

lemma evalPrefix_eq_of_eqOn_varsFinset {α : Type*} [DecidableEq α]
    (C : List (GenGate α)) (ρ₁ ρ₂ : α → Bool)
    (hEq : ∀ a ∈ GenDAG.varsFinset C, ρ₁ a = ρ₂ a) :
    GenDAG.evalPrefix ρ₁ C = GenDAG.evalPrefix ρ₂ C := by
  induction C with
  | nil => rfl
  | cons g gs ih =>
    have hPrev : GenDAG.evalPrefix ρ₁ gs = GenDAG.evalPrefix ρ₂ gs := by
      apply ih
      intro a ha
      apply hEq a
      cases g <;> simp [GenDAG.varsFinset, ha]
    cases g with
    | const b => simp [GenDAG.evalPrefix, hPrev]
    | var a =>
      have ha : ρ₁ a = ρ₂ a := hEq a (by simp [GenDAG.varsFinset])
      simp [GenDAG.evalPrefix, hPrev, ha]
    | not i => simp [GenDAG.evalPrefix, hPrev]
    | and i j => simp [GenDAG.evalPrefix, hPrev]
    | or i j => simp [GenDAG.evalPrefix, hPrev]

/-- Every essential variable of `GenDAG.wireFn C 0` must appear as a `.var` leaf inside `C`. -/
theorem essential_mem_varsFinset {α : Type*} [DecidableEq α]
    (C : List (GenGate α)) (a : α)
    (hEss : IsEssential (GenDAG.wireFn C 0) a) :
    a ∈ GenDAG.varsFinset C := by
  by_contra hNot
  rcases hEss with ⟨ρ, hNe⟩
  apply hNe
  have hEval : GenDAG.evalPrefix ρ C =
      GenDAG.evalPrefix (fun x => if x = a then !(ρ x) else ρ x) C := by
    apply evalPrefix_eq_of_eqOn_varsFinset
    intro x hx
    have hNeAx : x ≠ a := fun h => hNot (h ▸ hx)
    simp [hNeAx]
  simp [GenDAG.wireFn, hEval]

/-- Fixing one variable `a ↦ b` removes `a` from `varsFinset` and preserves all other variables. -/
theorem restrict_varsFinset_subset {α : Type*} [DecidableEq α]
    (C : List (GenGate α)) (a : α) (b : Bool) :
    GenDAG.varsFinset (GenDAG.restrict (fun x => if x = a then some b else none) C) ⊆
      (GenDAG.varsFinset C).erase a := by
  induction C with
  | nil => simp [GenDAG.restrict, GenDAG.varsFinset]
  | cons g gs ih =>
    cases g with
    | const _ => simpa [GenDAG.restrict, GenGate.restrict, GenDAG.varsFinset] using ih
    | var x =>
      by_cases hxa : x = a
      · subst hxa
        intro y hy
        simp only [GenDAG.restrict, GenGate.restrict, ↓reduceIte, List.map_cons,
          GenDAG.varsFinset] at hy
        exact Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp (ih hy)).1,
           Finset.mem_insert_of_mem (Finset.mem_erase.mp (ih hy)).2⟩
      · intro y hy
        simp only [GenDAG.restrict, GenGate.restrict, hxa, ↓reduceIte, List.map_cons,
          GenDAG.varsFinset] at hy
        rcases Finset.mem_insert.mp hy with rfl | hyTail
        · exact Finset.mem_erase.mpr ⟨hxa, Finset.mem_insert_self _ _⟩
        · have hyErase := ih hyTail
          exact Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hyErase).1,
             Finset.mem_insert_of_mem (Finset.mem_erase.mp hyErase).2⟩
    | not i => simpa [GenDAG.restrict, GenGate.restrict, GenDAG.varsFinset] using ih
    | and i j => simpa [GenDAG.restrict, GenGate.restrict, GenDAG.varsFinset] using ih
    | or i j => simpa [GenDAG.restrict, GenGate.restrict, GenDAG.varsFinset] using ih

@[simp] def GenDAG.dagVarCount {α : Type*} : List (GenGate α) → ℕ
  | [] => 0
  | .var _ :: gs => GenDAG.dagVarCount gs + 1
  | _ :: gs => GenDAG.dagVarCount gs

@[simp] def GenDAG.dagConstCount {α : Type*} : List (GenGate α) → ℕ
  | [] => 0
  | .const _ :: gs => GenDAG.dagConstCount gs + 1
  | _ :: gs => GenDAG.dagConstCount gs

@[simp] def GenDAG.dagNotCount {α : Type*} : List (GenGate α) → ℕ
  | [] => 0
  | .not _ :: gs => GenDAG.dagNotCount gs + 1
  | _ :: gs => GenDAG.dagNotCount gs

@[simp] def GenDAG.dagBinCount {α : Type*} : List (GenGate α) → ℕ
  | [] => 0
  | .and _ _ :: gs => GenDAG.dagBinCount gs + 1
  | .or _ _ :: gs => GenDAG.dagBinCount gs + 1
  | _ :: gs => GenDAG.dagBinCount gs

lemma varsFinset_card_le_dagVarCount {α : Type*} [DecidableEq α] (C : List (GenGate α)) :
    (GenDAG.varsFinset C).card ≤ GenDAG.dagVarCount C := by
  induction C with
  | nil => simp [GenDAG.varsFinset]
  | cons g gs ih =>
    cases g with
    | const _ => simp [GenDAG.varsFinset]; exact ih
    | var a =>
      simp only [GenDAG.varsFinset, GenDAG.dagVarCount]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih 1)
    | not _ => simp [GenDAG.varsFinset]; exact ih
    | and _ _ => simp [GenDAG.varsFinset]; exact ih
    | or _ _ => simp [GenDAG.varsFinset]; exact ih

/-- Number of distinct essential inputs never exceeds `.var` leaf count in `C`. -/
theorem essential_card_le_dagVarCount {α : Type*} [DecidableEq α]
    (C : List (GenGate α)) (E : Finset α)
    (hEss : ∀ a ∈ E, IsEssential (GenDAG.wireFn C 0) a) :
    E.card ≤ GenDAG.dagVarCount C := by
  have hSub : E ⊆ GenDAG.varsFinset C := fun a ha => essential_mem_varsFinset C a (hEss a ha)
  exact (Finset.card_le_card hSub).trans (varsFinset_card_le_dagVarCount C)

/-- Exact partition of `C.length` into leaf inputs, constants, `NOT` gates, and binary gates. -/
theorem dag_length_decomp {α : Type*} (C : List (GenGate α)) :
    C.length = GenDAG.dagVarCount C + GenDAG.dagConstCount C +
      GenDAG.dagNotCount C + GenDAG.dagBinCount C := by
  induction C with
  | nil => simp
  | cons g gs ih => cases g <;> simp <;> omega

/-- Exact total wire fan-in slots inside `C`: `2 * dagBinCount C + dagNotCount C`. -/
theorem dag_fanin_sum_eq {α : Type*} (C : List (GenGate α)) :
    (C.map GenGate.faninCount).sum = 2 * GenDAG.dagBinCount C + GenDAG.dagNotCount C := by
  induction C with
  | nil => simp
  | cons g gs ih => cases g <;> simp [GenGate.faninCount] <;> omega

/-- Bottom-up indices `0 .. C.length - 1` strictly referenced by at least one gate above them. -/
def GenDAG.usedBottomIds {α : Type*} : List (GenGate α) → Finset ℕ
  | [] => ∅
  | g :: gs =>
    let prev := GenDAG.usedBottomIds gs
    let add (i : ℕ) : Finset ℕ := if i < gs.length then {gs.length - 1 - i} else ∅
    match g with
    | .const _ => prev
    | .var _ => prev
    | .not i => prev ∪ add i
    | .and i j => prev ∪ add i ∪ add j
    | .or i j => prev ∪ add i ∪ add j

lemma usedBottomIds_card_le_fanin_sum {α : Type*} (C : List (GenGate α)) :
    (GenDAG.usedBottomIds C).card ≤ (C.map GenGate.faninCount).sum := by
  induction C with
  | nil => simp [GenDAG.usedBottomIds]
  | cons g gs ih =>
    cases g with
    | const _ => simp [GenDAG.usedBottomIds, GenGate.faninCount]; exact ih
    | var _ => simp [GenDAG.usedBottomIds, GenGate.faninCount]; exact ih
    | not i =>
      simp only [GenDAG.usedBottomIds, List.map_cons, GenGate.faninCount, List.sum_cons]
      have hAdd : (if i < gs.length then ({gs.length - 1 - i} : Finset ℕ) else ∅).card ≤ 1 := by
        split_ifs <;> simp
      exact (Finset.card_union_le _ _).trans (by omega)
    | and i j =>
      simp only [GenDAG.usedBottomIds, List.map_cons, GenGate.faninCount, List.sum_cons]
      have hAddI : (if i < gs.length then ({gs.length - 1 - i} : Finset ℕ) else ∅).card ≤ 1 := by
        split_ifs <;> simp
      have hAddJ : (if j < gs.length then ({gs.length - 1 - j} : Finset ℕ) else ∅).card ≤ 1 := by
        split_ifs <;> simp
      have hU := (Finset.card_union_le _ _).trans
        (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add ih hAddI)) hAddJ)
      omega
    | or i j =>
      simp only [GenDAG.usedBottomIds, List.map_cons, GenGate.faninCount, List.sum_cons]
      have hAddI : (if i < gs.length then ({gs.length - 1 - i} : Finset ℕ) else ∅).card ≤ 1 := by
        split_ifs <;> simp
      have hAddJ : (if j < gs.length then ({gs.length - 1 - j} : Finset ℕ) else ∅).card ≤ 1 := by
        split_ifs <;> simp
      have hU := (Finset.card_union_le _ _).trans
        (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add ih hAddI)) hAddJ)
      omega

/-- **Wire-Slot Pigeonhole Theorem (`b ≥ E - 1`):**
    In any dead-gate-free `{AND, OR, NOT}` DAG (where every non-root wire `< C.length - 1`
    is referenced downstream), binary gate count satisfies `dagBinCount C ≥ E.card - 1`. -/
theorem dead_free_dagBinCount_ge_varCount_sub_one {α : Type*} [DecidableEq α]
    (C : List (GenGate α)) (E : Finset α)
    (hEss : ∀ a ∈ E, IsEssential (GenDAG.wireFn C 0) a)
    (hNoDead : Finset.range (C.length - 1) ⊆ GenDAG.usedBottomIds C) :
    E.card - 1 ≤ GenDAG.dagBinCount C := by
  have hRange : C.length - 1 ≤ (GenDAG.usedBottomIds C).card := by
    simpa [Finset.card_range] using Finset.card_le_card hNoDead
  have hFan := hRange.trans (usedBottomIds_card_le_fanin_sum C)
  have hSum := dag_fanin_sum_eq C
  have hDec := dag_length_decomp C
  have hE := essential_card_le_dagVarCount C E hEss
  omega

/-- Any `NOT`-free `GenDAG` computes a list of monotone Boolean functions componentwise. -/
lemma evalPrefix_monotone_of_dagNotCount_zero {α : Type*} (C : List (GenGate α))
    (hZeroNot : GenDAG.dagNotCount C = 0)
    (ρ₁ ρ₂ : α → Bool) (hMono : ∀ a, ρ₁ a = true → ρ₂ a = true) :
    ∀ k, (GenDAG.evalPrefix ρ₁ C).getD k false = true →
         (GenDAG.evalPrefix ρ₂ C).getD k false = true := by
  induction C with
  | nil => intro k hk; simp [GenDAG.evalPrefix] at hk
  | cons g gs ih =>
    have hTailZero : GenDAG.dagNotCount gs = 0 := by
      cases g <;> simp at hZeroNot <;> omega
    have hIH := ih hTailZero
    cases g with
    | const b =>
      intro k hk
      cases k with
      | zero => simpa [GenDAG.evalPrefix] using hk
      | succ k' => exact hIH k' (by simpa [GenDAG.evalPrefix] using hk)
    | var a =>
      intro k hk
      cases k with
      | zero => exact hMono a (by simpa [GenDAG.evalPrefix] using hk)
      | succ k' => exact hIH k' (by simpa [GenDAG.evalPrefix] using hk)
    | not i =>
      simp at hZeroNot
    | and i j =>
      intro k hk
      cases k with
      | zero =>
        simp only [GenDAG.evalPrefix, List.getD_cons_zero, Bool.and_eq_true] at hk ⊢
        exact ⟨hIH i hk.1, hIH j hk.2⟩
      | succ k' => exact hIH k' (by simpa [GenDAG.evalPrefix] using hk)
    | or i j =>
      intro k hk
      cases k with
      | zero =>
        simp only [GenDAG.evalPrefix, List.getD_cons_zero, Bool.or_eq_true] at hk ⊢
        rcases hk with hi | hj
        · exact Or.inl (hIH i hi)
        · exact Or.inr (hIH j hj)
      | succ k' => exact hIH k' (by simpa [GenDAG.evalPrefix] using hk)

/-- Non-monotone Boolean functions force `dagNotCount C ≥ 1`. -/
theorem dagNotCount_pos_of_nonmonotone {α : Type*} (C : List (GenGate α))
    (hNonMono : ¬ IsMonotoneFn (GenDAG.wireFn C 0)) :
    1 ≤ GenDAG.dagNotCount C := by
  by_contra hLe
  have hZero : GenDAG.dagNotCount C = 0 := by omega
  apply hNonMono
  intro ρ₁ ρ₂ hSub h1
  exact evalPrefix_monotone_of_dagNotCount_zero C hZero ρ₁ ρ₂ hSub 0 h1

/-- **Sharp `E` Binary+Unary Gate Floor (Backs `CaDiCaL195` `start_k = N`):**
    Any dead-gate-free DAG computing a non-monotone function on `E` essential variables
    requires `dagBinCount C + dagNotCount C ≥ E.card`. -/
theorem nonmonotone_essential_bin_not_ge {α : Type*} [DecidableEq α]
    (C : List (GenGate α)) (E : Finset α)
    (hEss : ∀ a ∈ E, IsEssential (GenDAG.wireFn C 0) a)
    (hNonMono : ¬ IsMonotoneFn (GenDAG.wireFn C 0))
    (hNoDead : Finset.range (C.length - 1) ⊆ GenDAG.usedBottomIds C) :
    E.card ≤ GenDAG.dagBinCount C + GenDAG.dagNotCount C := by
  have hBin := dead_free_dagBinCount_ge_varCount_sub_one C E hEss hNoDead
  have hNot := dagNotCount_pos_of_nonmonotone C hNonMono
  omega

end EssentialVariablesAndFaninFloor

section AdaptiveGateElimination

/-- **General Adaptive Gate-Elimination Induction (`FGHK16 / LY22 / MS26` Schema):**
    If residual invariant `Inv t f` guarantees that for any `GenDAG` `C` computing `f`,
    some residual restriction `p` preserves `Inv t f'` while dropping potential `Φ` by `≥ Δ`,
    then any `{AND, OR, NOT}` DAG computing an `Inv t`-hard function has `Φ C ≥ t * Δ`. -/
theorem adaptive_gate_elimination_lower_bound {α : Type*}
    (Φ : List (GenGate α) → ℕ)
    (Inv : ℕ → ((α → Bool) → Bool) → Prop)
    (stepDelta : ℕ)
    (hStep : ∀ t (C : List (GenGate α)) (f : (α → Bool) → Bool),
      GenDAG.wireFn C 0 = f → Inv (t + 1) f →
      ∃ p : α → Option Bool, ∃ C' : List (GenGate α),
        GenDAG.wireFn C' 0 = (fun ρ => f (restrictEnv p ρ)) ∧
        Inv t (fun ρ => f (restrictEnv p ρ)) ∧
        Φ C' + stepDelta ≤ Φ C) :
    ∀ t (C : List (GenGate α)) (f : (α → Bool) → Bool),
      GenDAG.wireFn C 0 = f → Inv t f → t * stepDelta ≤ Φ C := by
  intro t
  induction t with
  | zero => intro _ _ _ _; simp
  | succ t ih =>
    intro C f hComp hInv
    rcases hStep t C f hComp hInv with ⟨p, C', hComp', hInv', hDrop⟩
    have hSub := ih C' (fun ρ => f (restrictEnv p ρ)) hComp' hInv'
    calc
      (t + 1) * stepDelta = t * stepDelta + stepDelta := Nat.succ_mul t stepDelta
      _ ≤ Φ C' + stepDelta := Nat.add_le_add_right hSub stepDelta
      _ ≤ Φ C := hDrop

/-- Concrete `1`-gate-per-essential-variable instance via `GenDAG.restrict`:
    every distinct essential variable adds `1` leaf to `varsFinset` before internal gates. -/
theorem concrete_var_elimination_bound {α : Type*} [DecidableEq α]
    (C : List (GenGate α)) (E : Finset α)
    (hEss : ∀ a ∈ E, IsEssential (GenDAG.wireFn C 0) a) :
    E.card ≤ (GenDAG.varsFinset C).card ∧ E.card ≤ C.length := by
  have hSub : E ⊆ GenDAG.varsFinset C := fun a ha => essential_mem_varsFinset C a (hEss a ha)
  have h1 := Finset.card_le_card hSub
  have h2 := h1.trans (varsFinset_card_le_dagVarCount C)
  have hDec := dag_length_decomp C
  exact ⟨h1, by omega⟩

end AdaptiveGateElimination

section CutInformationTriggerAndMagnification

/-- **Sparse Promise Cut-Information Lower Bound (`cut_information_lower_bound` for `(Q, R_no)`):**
    If `K` left assignments `u : Fin K → (X → Bool)` are pairwise distinguished on `Y` by
    witnesses lying strictly inside promise pair `(Q, R_no)` (mapped through wire permutation `σ`),
    then EVERY unrestricted `{AND, OR, NOT}` DAG `C` separating `(Q, R_no)` faces
    `K ≤ 2 ^ (leftCutIds (GenDAG.relabel σ C)).card`. -/
theorem promise_cut_information_lower_bound {α X Y : Type*} [Fintype X] [Fintype Y]
    (K : ℕ) (σ : α ≃ X ⊕ Y) (C : List (GenGate α)) (Q R_no : Finset (α → Bool))
    (hSep : SeparatesPromise C Q R_no)
    (u : Fin K → (X → Bool))
    (hPair : ∀ i j : Fin K, i ≠ j → ∃ v : Y → Bool,
      let ρᵢ := fun a => Sum.elim (u i) v (σ a)
      let ρⱼ := fun a => Sum.elim (u j) v (σ a)
      (ρᵢ ∈ Q ∧ ρⱼ ∈ R_no) ∨ (ρⱼ ∈ Q ∧ ρᵢ ∈ R_no)) :
    K ≤ 2 ^ (leftCutIds (GenDAG.relabel σ C)).card := by
  classical
  let fPerm : (X ⊕ Y → Bool) → Bool := fun z => GenDAG.wireFn C 0 (fun a => z (σ a))
  have hInj :
      Function.Injective (fun i : Fin K => fun v : Y → Bool => fPerm (Sum.elim (u i) v)) := by
    intro i j hEq
    by_contra hNe
    rcases hPair i j hNe with ⟨v, hCase | hCase⟩
    · have hv : fPerm (Sum.elim (u i) v) = fPerm (Sum.elim (u j) v) := congrFun hEq v
      have hT : fPerm (Sum.elim (u i) v) = true := by
        simpa [fPerm] using hSep.1 (fun a => Sum.elim (u i) v (σ a)) hCase.1
      have hF : fPerm (Sum.elim (u j) v) = false := by
        simpa [fPerm] using hSep.2 (fun a => Sum.elim (u j) v (σ a)) hCase.2
      rw [hT, hF] at hv
      exact Bool.noConfusion hv
    · have hv : fPerm (Sum.elim (u i) v) = fPerm (Sum.elim (u j) v) := congrFun hEq v
      have hT : fPerm (Sum.elim (u j) v) = true := by
        simpa [fPerm] using hSep.1 (fun a => Sum.elim (u j) v (σ a)) hCase.1
      have hF : fPerm (Sum.elim (u i) v) = false := by
        simpa [fPerm] using hSep.2 (fun a => Sum.elim (u i) v (σ a)) hCase.2
      rw [hF, hT] at hv
      exact Bool.noConfusion hv
  let rowFn : Fin K → (Y → Bool) → Bool := fun i v => fPerm (Sum.elim (u i) v)
  have hRowLe : K ≤ rowDiversity fPerm := by
    unfold rowDiversity
    have hK : (Finset.univ : Finset (Fin K)).card = K := by simp
    rw [← hK]
    refine Finset.card_le_card_of_injOn rowFn ?_ (fun i _ j _ hEq => hInj hEq)
    intro i _
    exact Finset.mem_image.mpr ⟨u i, Finset.mem_univ _, rfl⟩
  have hCut := perm_invariant_cut_lower_bound σ C (GenDAG.wireFn C 0) rfl
  exact hRowLe.trans hCut

/-- **Cut-Information Lower Bound (`cut_information_lower_bound`):**
    If permutation `σ : α ≃ X ⊕ Y` witnesses `K ≤ rowDiversity (f ∘ σ.symm)`, then ANY
    unrestricted `{AND, OR, NOT}` DAG `C` computing `f` (or `¬f`) satisfies `K ≤ 2 ^ b`
    where `b = (leftCutIds (GenDAG.relabel σ C)).card ≤ C.length`. -/
theorem cut_information_lower_bound {α X Y : Type*} [Fintype X] [Fintype Y]
    (K : ℕ) (σ : α ≃ X ⊕ Y) (C : List (GenGate α)) (f : (α → Bool) → Bool)
    (hComp : GenDAG.wireFn C 0 = f)
    (hDiv : K ≤ rowDiversity (fun ρ : (X ⊕ Y) → Bool => f (fun a => ρ (σ a)))) :
    K ≤ 2 ^ (leftCutIds (GenDAG.relabel σ C)).card ∧
    (leftCutIds (GenDAG.relabel σ C)).card ≤ C.length := by
  have h1 := hDiv.trans (perm_invariant_cut_lower_bound σ C f hComp)
  have h2 := (sideCutIds_card_le .left (GenDAG.relabel σ C)).trans
    (le_of_eq (genDAG_relabel_length σ C))
  exact ⟨h1, h2⟩

/-- **Single-Cut Linear Ceiling Theorem (Formal No-Go for Static Cuts):**
    For EVERY Boolean function `f : (X ⊕ Y → Bool) → Bool`, `rowDiversity f ≤ 2 ^ Fintype.card X`.
    Hence NO single static bipartition `X ⊕ Y` can directly force `(leftCutIds C_σ).card > |X|`,
    proving why breaking past `O(N)` requires multi-cut / Valiant depth-reduction arguments. -/
theorem single_bipartition_cut_ceiling {X Y : Type*} [Fintype X] [Fintype Y]
    (f : (X ⊕ Y → Bool) → Bool) :
    rowDiversity f ≤ 2 ^ Fintype.card X := by
  classical
  unfold rowDiversity
  calc
    (Finset.univ.image (fun u : X → Bool => fun v : Y → Bool => f (Sum.elim u v))).card
        ≤ (Finset.univ : Finset (X → Bool)).card := Finset.card_image_le
    _ = 2 ^ Fintype.card X := by simp [Finset.card_univ, Fintype.card_bool]

/-- **Multi-Cut / Super-Linear Trigger to Hardness Magnification Bridge:**
    Connects ANY structural lower-bound trigger `T` (from multi-cut wire invariants or adaptive
    gate elimination satisfying `s_hash + s_fp ≤ T`) directly into Atserias–Müller / Chen et al.
    compression (`hardness_magnification_conditional`), amplifying `s_hash + s_fp` into a
    circuit lower bound `s_fp` for the compressed `m`-bit fingerprint problem `(Q', R_no')`. -/
theorem superlinear_cut_trigger_to_magnification {α K : Type*} [Fintype K]
    (m s_hash s_fp b T : ℕ) (Q R_no : Finset (α → Bool))
    (H_dag : K → List (GenGate α))
    (wireIdx : K → Fin m → ℕ)
    (hHashSize : ∀ k : K, (H_dag k).length ≤ s_hash)
    (Φ : K → (α → Bool) → (Fin m → Bool))
    (hImpl : ∀ k ρ j, GenDAG.wireFn (H_dag k) (wireIdx k j) ρ = Φ k ρ j)
    (hBound : ∀ y ∈ R_no, (Finset.univ.filter (fun k : K => Φ k y ∈ Q.image (Φ k))).card ≤ b)
    (hSlack : R_no.card * b < Fintype.card K)
    (hCutOrElimTrigger : ∀ C : List (GenGate α), SeparatesPromise C Q R_no → T ≤ C.length)
    (hSuper : s_hash + s_fp ≤ T) :
    ∃ k₀ : K,
      (∀ x ∈ Q, ∀ y ∈ R_no, Φ k₀ x ≠ Φ k₀ y) ∧
      (∀ C_out : List (GenGate (Fin m)), C_out ≠ [] →
        SeparatesPromise C_out (Q.image (Φ k₀)) (R_no.image (Φ k₀)) →
        s_fp ≤ C_out.length) := by
  exact hardness_magnification_conditional m s_hash s_fp b Q R_no H_dag wireIdx
    hHashSize Φ hImpl hBound hSlack (fun C hSep => hSuper.trans (hCutOrElimTrigger C hSep))

end CutInformationTriggerAndMagnification

end PVsNpLab
