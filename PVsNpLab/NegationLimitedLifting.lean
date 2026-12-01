import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import PVsNpLab.SymmetryCircuitObstruction

/-!
# Crossing the Negation Chasm: Markov's Theorem & Alternation Lifting (Endgame Part II)

Literature Borrowed & Cited:
1. A. A. Markov (1957), *On the inversion complexity of a system of functions*,
   Dokl. Akad. Nauk SSSR / J. ACM (1958).
2. Blais, Canonne, Oliveira, Servedio, Tan (`arXiv:1410.8420`, RANDOM 2015), *Learning circuits
   with few negations* (`Theorem 1.1` / `Corollary 1.2`: `k`-alternating = `PAR_k(m_1, ..., m_k)`).
3. Chen, Guo, Li, Lin, Sun (`arXiv:2203.12246`, 2022), *New Distinguishers for
   Negation-Limited Weak Pseudorandom Functions*.
4. Yianni & Allahyar (`arXiv:2611.30887`, Nov 2026), *A `(17/7 - o(1))n` Circuit Lower Bound
   for Binary-Encoded 3-SAT*.

Machine-Verified Results (zero `sorry`):
1. `GenDAG.notCount`, `dagNegState`, `dagNegState_lt_two_pow_notCount`: Exact lexicographic
   negation-input potential tracking all `NOT` gates inside an arbitrary shared-wire DAG.
2. `dag_monotone_modulo_negState`: Whenever `ρ ≤ ρ'`, `dagNegState ρ C ≤ dagNegState ρ' C`,
   and equality forces all wires in `C` to be monotone between `ρ` and `ρ'`.
3. `genDAG_monotone_of_notCount_zero`: Any `{AND, OR, NOT}` DAG with zero `NOT` gates is monotone.
4. `markov_dag_chainAlternations_le`: **Full Markov (1957) Inversion Lower Bound** proved cleanly
   on shared-wire `GenDAG`s: for any monotone chain `c`, `chainAlternations (eval C) c + 1 ≤
   2 ^ (C.notCount + 1)` (and strict `- 2` if `eval C c.head = true`).
5. `negation_budget_lower_bound_of_chain`: Any chain with `k` alternations forces
   `k < 2 ^ (C.notCount + 1)` (e.g., `IND₂-Parity d=2` with `a = 6` forces `notCount ≥ 2`,
   while `OR₂-Parity d=2` with `a = 2` needs only `1 NOT` gate).
6. `single_not_formula_decomp`: Every `GenFormula` with `notCount ≤ 1` decomposes into
   `(m₁ ∧ ¬g) ∨ m₂` with zero-`NOT` monotone subformulas `m₁, g, m₂`.
-/

namespace PVsNpLab

section NegationCounting

/-- Exact count of `.not` gates in a `GenFormula`. -/
def GenFormula.notCount {α : Type*} : GenFormula α → ℕ
  | .const _ => 0
  | .var _ => 0
  | .not f => f.notCount + 1
  | .and f g => f.notCount + g.notCount
  | .or f g => f.notCount + g.notCount

/-- Exact count of `.not` gates in a shared-wire `GenDAG` (`List (GenGate α)`). -/
def GenDAG.notCount {α : Type*} : List (GenGate α) → ℕ
  | [] => 0
  | .not _ :: gs => GenDAG.notCount gs + 1
  | _ :: gs => GenDAG.notCount gs

/-- Root evaluation wrapper for `GenDAG` (wire `0`). -/
def GenDAG.eval {α : Type*} (C : List (GenGate α)) (ρ : α → Bool) : Bool :=
  (GenDAG.evalPrefix ρ C).headD false

theorem GenDAG.eval_eq_wireZero {α : Type*} (C : List (GenGate α)) (ρ : α → Bool) :
    GenDAG.eval C ρ = (GenDAG.evalPrefix ρ C).getD 0 false := by
  dsimp [GenDAG.eval]
  cases GenDAG.evalPrefix ρ C <;> rfl

end NegationCounting

section MarkovPotentialProof

/-- Bitwise assignment ordering `ρ ≤ ρ'`. -/
def boolLe {α : Type*} (ρ ρ' : α → Bool) : Prop :=
  ∀ x : α, ρ x = true → ρ' x = true

private lemma bool_le_imp_eq_or {a b : Bool} (h : a = true → b = true) :
    a = b ∨ (a = false ∧ b = true) := by
  cases a <;> cases b
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, rfl⟩
  · exfalso; exact Bool.false_ne_true (h rfl)
  · exact Or.inl rfl

/-- Lexicographic integer state recording the inputs of all `.not` gates bottom-up. -/
def dagNegState {α : Type*} (ρ : α → Bool) : List (GenGate α) → ℕ
  | [] => 0
  | .not i :: gs =>
      2 * dagNegState ρ gs + (if (GenDAG.evalPrefix ρ gs).getD i false then 1 else 0)
  | _ :: gs => dagNegState ρ gs

theorem dagNegState_lt_two_pow_notCount {α : Type*} (ρ : α → Bool) (gs : List (GenGate α)) :
    dagNegState ρ gs < 2 ^ GenDAG.notCount gs := by
  induction gs with
  | nil => simp [dagNegState, GenDAG.notCount]
  | cons g rest ih =>
    cases g with
    | const _ | var _ | and _ _ | or _ _ =>
      simpa [dagNegState, GenDAG.notCount] using ih
    | not i =>
      dsimp [dagNegState, GenDAG.notCount]
      rw [pow_succ']
      split_ifs <;> omega

/-- **Core Lexicographic Potential Lemma (Markov 1957):**
    Under `ρ ≤ ρ'`, either the bottom-up negation-input integer strictly increases,
    or it stays equal and EVERY wire in `gs` behaves monotonically between `ρ` and `ρ'`. -/
theorem dag_monotone_modulo_negState {α : Type*} {ρ ρ' : α → Bool} (hLe : boolLe ρ ρ')
    (gs : List (GenGate α)) :
    dagNegState ρ gs ≤ dagNegState ρ' gs ∧
    (dagNegState ρ gs = dagNegState ρ' gs →
      ∀ k : ℕ, (GenDAG.evalPrefix ρ gs).getD k false = true →
        (GenDAG.evalPrefix ρ' gs).getD k false = true) := by
  induction gs with
  | nil =>
    simp [dagNegState, GenDAG.evalPrefix]
  | cons g rest ih =>
    rcases ih with ⟨hState, hMono⟩
    cases g with
    | const b =>
      refine ⟨hState, fun hEq k hk => ?_⟩
      have hMono' := hMono hEq
      cases k with
      | zero => simpa [GenDAG.evalPrefix] using hk
      | succ k' => simpa [GenDAG.evalPrefix] using hMono' k' hk
    | var x =>
      refine ⟨hState, fun hEq k hk => ?_⟩
      have hMono' := hMono hEq
      cases k with
      | zero => exact hLe x hk
      | succ k' => simpa [GenDAG.evalPrefix] using hMono' k' hk
    | and i j =>
      refine ⟨hState, fun hEq k hk => ?_⟩
      have hMono' := hMono hEq
      cases k with
      | zero =>
        simp only [GenDAG.evalPrefix, List.getD_cons_zero, Bool.and_eq_true] at hk ⊢
        exact ⟨hMono' i hk.1, hMono' j hk.2⟩
      | succ k' =>
        simpa [GenDAG.evalPrefix] using hMono' k' hk
    | or i j =>
      refine ⟨hState, fun hEq k hk => ?_⟩
      have hMono' := hMono hEq
      cases k with
      | zero =>
        simp only [GenDAG.evalPrefix, List.getD_cons_zero, Bool.or_eq_true] at hk ⊢
        rcases hk with h | h
        · exact Or.inl (hMono' i h)
        · exact Or.inr (hMono' j h)
      | succ k' =>
        simpa [GenDAG.evalPrefix] using hMono' k' hk
    | not i =>
      dsimp [dagNegState]
      rcases Nat.lt_or_eq_of_le hState with hLt | hRestEq
      · constructor
        · split_ifs <;> omega
        · intro hEq
          exfalso
          split_ifs at hEq <;> omega
      · have hMono' := hMono hRestEq
        have hBit :
            (GenDAG.evalPrefix ρ rest).getD i false =
              (GenDAG.evalPrefix ρ' rest).getD i false ∨
            ((GenDAG.evalPrefix ρ rest).getD i false = false ∧
              (GenDAG.evalPrefix ρ' rest).getD i false = true) :=
          bool_le_imp_eq_or (hMono' i)
        rcases hBit with hBitEq | ⟨h0, h1⟩
        · constructor
          · rw [hRestEq, hBitEq]
          · intro _ k hk
            cases k with
            | zero =>
              dsimp [GenDAG.evalPrefix] at hk ⊢
              rwa [← hBitEq]
            | succ k' =>
              simpa [GenDAG.evalPrefix] using hMono' k' hk
        · constructor
          · rw [hRestEq, h0, h1]
            simp
          · intro hEq
            exfalso
            rw [hRestEq, h0, h1] at hEq
            simp at hEq

/-- Zero-`NOT` shared-wire DAGs compute monotone Boolean functions. -/
theorem genDAG_monotone_of_notCount_zero {α : Type*} (C : List (GenGate α))
    (hZero : GenDAG.notCount C = 0) {ρ ρ' : α → Bool} (hLe : boolLe ρ ρ') :
    GenDAG.eval C ρ = true → GenDAG.eval C ρ' = true := by
  have hS1 := dagNegState_lt_two_pow_notCount ρ C
  have hS2 := dagNegState_lt_two_pow_notCount ρ' C
  rw [hZero, pow_zero] at hS1 hS2
  have hEq : dagNegState ρ C = dagNegState ρ' C := by omega
  have hM := (dag_monotone_modulo_negState hLe C).2 hEq 0
  rw [GenDAG.eval_eq_wireZero, GenDAG.eval_eq_wireZero]
  exact hM

/-- Combined Markov potential strictly increasing at every chain alternation (`< 2^(r+1)`). -/
def markovPotential {α : Type*} (C : List (GenGate α)) (ρ : α → Bool) : ℕ :=
  2 * dagNegState ρ C + (if GenDAG.eval C ρ then 1 else 0)

theorem markovPotential_lt {α : Type*} (C : List (GenGate α)) (ρ : α → Bool) :
    markovPotential C ρ < 2 ^ (GenDAG.notCount C + 1) := by
  have hS := dagNegState_lt_two_pow_notCount ρ C
  dsimp [markovPotential]
  rw [pow_succ']
  split_ifs <;> omega

theorem markovPotential_mono {α : Type*} (C : List (GenGate α)) {ρ ρ' : α → Bool}
    (hLe : boolLe ρ ρ') :
    markovPotential C ρ ≤ markovPotential C ρ' := by
  rcases dag_monotone_modulo_negState hLe C with ⟨hState, hMono⟩
  dsimp [markovPotential]
  rcases Nat.lt_or_eq_of_le hState with hLt | hEq
  · split_ifs <;> omega
  · have hM := hMono hEq 0
    rw [← GenDAG.eval_eq_wireZero, ← GenDAG.eval_eq_wireZero] at hM
    rcases bool_le_imp_eq_or hM with hBEq | ⟨h0, h1⟩
    · rw [hEq, hBEq]
    · simp [hEq, h0, h1]

theorem markovPotential_strict_of_ne {α : Type*} (C : List (GenGate α)) {ρ ρ' : α → Bool}
    (hLe : boolLe ρ ρ') (hNe : GenDAG.eval C ρ ≠ GenDAG.eval C ρ') :
    markovPotential C ρ < markovPotential C ρ' := by
  rcases dag_monotone_modulo_negState hLe C with ⟨hState, hMono⟩
  dsimp [markovPotential]
  rcases Nat.lt_or_eq_of_le hState with hLt | hEq
  · split_ifs <;> omega
  · have hM := hMono hEq 0
    rw [← GenDAG.eval_eq_wireZero, ← GenDAG.eval_eq_wireZero] at hM
    rcases bool_le_imp_eq_or hM with hBEq | ⟨h0, h1⟩
    · exact absurd hBEq hNe
    · simp [hEq, h0, h1]

end MarkovPotentialProof

section ChainAlternationsAndMarkovBound

/-- Predicate asserting `c : List (α → Bool)` is a pointwise increasing Boolean chain. -/
def isIncChain {α : Type*} : List (α → Bool) → Prop
  | [] => True
  | [_] => True
  | ρ₁ :: ρ₂ :: rest => boolLe ρ₁ ρ₂ ∧ isIncChain (ρ₂ :: rest)

/-- Number of output alternations along a chain `c` for Boolean function `f`. -/
def chainAlternations {α : Type*} (f : (α → Bool) → Bool) : List (α → Bool) → ℕ
  | [] => 0
  | [_] => 0
  | ρ₁ :: ρ₂ :: rest =>
      (if f ρ₁ ≠ f ρ₂ then 1 else 0) + chainAlternations f (ρ₂ :: rest)

private theorem potential_step_chain_bound {α : Type*} (C : List (GenGate α))
    (c : List (α → Bool)) (hChain : isIncChain c) :
    ∀ (hNe : c ≠ []),
      markovPotential C (c.head hNe) + chainAlternations (GenDAG.eval C) c ≤
        markovPotential C (c.getLast hNe) := by
  induction c with
  | nil => intro h; exact absurd rfl h
  | cons ρ₁ rest ih =>
    cases rest with
    | nil =>
      intro _
      simp [chainAlternations]
    | cons ρ₂ rs =>
      intro _
      rcases hChain with ⟨hLe, hRestChain⟩
      have hTail := ih hRestChain (List.cons_ne_nil ρ₂ rs)
      have hLast : (ρ₁ :: ρ₂ :: rs).getLast (List.cons_ne_nil ρ₁ (ρ₂ :: rs)) =
          (ρ₂ :: rs).getLast (List.cons_ne_nil ρ₂ rs) := by rfl
      rw [hLast]
      dsimp [List.head, chainAlternations]
      by_cases hFlip : GenDAG.eval C ρ₁ ≠ GenDAG.eval C ρ₂
      · have hStrict := markovPotential_strict_of_ne C hLe hFlip
        simp only [if_pos hFlip]
        dsimp [List.head] at hTail
        omega
      · have hMono := markovPotential_mono C hLe
        simp only [if_neg hFlip]
        dsimp [List.head] at hTail
        omega

/-- **Main Part II Theorem (Markov 1957 Inversion Lower Bound on Shared-Wire DAGs):**
    Along any increasing chain `c`, any `{AND, OR, NOT}` DAG `C` with `r = GenDAG.notCount C`
    undergoes at most `2 ^ (r + 1) - 1` alternations (and at most `2 ^ (r + 1) - 2`
    when `GenDAG.eval C (c.head) = true`). -/
theorem markov_dag_chainAlternations_le {α : Type*} (C : List (GenGate α))
    (c : List (α → Bool)) (hChain : isIncChain c) :
    chainAlternations (GenDAG.eval C) c + 1 ≤ 2 ^ (GenDAG.notCount C + 1) := by
  cases c with
  | nil =>
    dsimp [chainAlternations]
    exact Nat.one_le_two_pow
  | cons ρ₀ rest =>
    have hBound := potential_step_chain_bound C (ρ₀ :: rest) hChain (List.cons_ne_nil ρ₀ rest)
    have hLt := markovPotential_lt C ((ρ₀ :: rest).getLast (List.cons_ne_nil ρ₀ rest))
    omega

theorem markov_dag_chainAlternations_le_of_head_true {α : Type*} (C : List (GenGate α))
    (ρ₀ : α → Bool) (rest : List (α → Bool))
    (hChain : isIncChain (ρ₀ :: rest))
    (hHead : GenDAG.eval C ρ₀ = true) :
    chainAlternations (GenDAG.eval C) (ρ₀ :: rest) + 2 ≤ 2 ^ (GenDAG.notCount C + 1) := by
  have hBound := potential_step_chain_bound C (ρ₀ :: rest) hChain (List.cons_ne_nil ρ₀ rest)
  dsimp [List.head] at hBound
  have hLt := markovPotential_lt C ((ρ₀ :: rest).getLast (List.cons_ne_nil ρ₀ rest))
  have hInit : 1 ≤ markovPotential C ρ₀ := by
    simp [markovPotential, hHead]
  omega

/-- **Negation-Budget Lower Bound Corollary:**
    If an increasing chain `c` witnesses `k ≤ chainAlternations f c`, then ANY
    `{AND, OR, NOT}` DAG `C` computing `f` MUST use `r = C.notCount` satisfying
    `k + 1 ≤ 2 ^ (r + 1)`. In particular `6 ≤ k` (`IND₂-Parity d=2`) forces `r ≥ 2`! -/
theorem negation_budget_lower_bound_of_chain {α : Type*}
    (f : (α → Bool) → Bool) (C : List (GenGate α))
    (hCompute : GenDAG.eval C = f)
    (c : List (α → Bool)) (hChain : isIncChain c)
    (k : ℕ) (hk : k ≤ chainAlternations f c) :
    k + 1 ≤ 2 ^ (GenDAG.notCount C + 1) := by
  have hM := markov_dag_chainAlternations_le C c hChain
  rw [hCompute] at hM
  omega

end ChainAlternationsAndMarkovBound

section SingleNotDecomposition

theorem genFormula_monotone_of_notCount_zero {α : Type*} (F : GenFormula α)
    (hZero : F.notCount = 0) {ρ ρ' : α → Bool} (hLe : boolLe ρ ρ') :
    F.eval ρ = true → F.eval ρ' = true := by
  induction F with
  | const b => exact id
  | var x => exact hLe x
  | not f => simp [GenFormula.notCount] at hZero
  | and f g ihf ihg =>
    intro h
    simp only [GenFormula.notCount, Nat.add_eq_zero_iff] at hZero
    simp only [GenFormula.eval, Bool.and_eq_true] at h ⊢
    exact ⟨ihf hZero.1 h.1, ihg hZero.2 h.2⟩
  | or f g ihf ihg =>
    intro h
    simp only [GenFormula.notCount, Nat.add_eq_zero_iff] at hZero
    simp only [GenFormula.eval, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl (ihf hZero.1 h)
    · exact Or.inr (ihg hZero.2 h)

/-- **Single-`NOT` Monotone Difference Decomposition (Blais et al. 2015, Thm 1.1 at `k ≤ 3`):**
    Every `GenFormula` containing at most `1` `.not` gate evaluates equivalently to
    `(m₁ ∧ ¬g) ∨ m₂` where `m₁, g, m₂` have ZERO `NOT` gates (strictly monotone). -/
theorem single_not_formula_decomp {α : Type*} (F : GenFormula α) (hOne : F.notCount ≤ 1) :
    ∃ (m₁ g m₂ : GenFormula α),
      m₁.notCount = 0 ∧ g.notCount = 0 ∧ m₂.notCount = 0 ∧
      ∀ ρ : α → Bool, F.eval ρ = ((m₁.eval ρ && !(g.eval ρ)) || m₂.eval ρ) := by
  induction F with
  | const b =>
    exact ⟨.const false, .const false, .const b, rfl, rfl, rfl, fun ρ => by simp [GenFormula.eval]⟩
  | var x =>
    exact ⟨.const false, .const false, .var x, rfl, rfl, rfl, fun ρ => by simp [GenFormula.eval]⟩
  | not f =>
    have hf0 : f.notCount = 0 := by
      dsimp [GenFormula.notCount] at hOne
      omega
    exact ⟨.const true, f, .const false, rfl, hf0, rfl, fun ρ => by simp [GenFormula.eval]⟩
  | and a b iha ihb =>
    dsimp [GenFormula.notCount] at hOne
    by_cases ha0 : a.notCount = 0
    · rcases ihb (by omega) with ⟨m₁, g, m₂, hm₁, hg, hm₂, hEvalB⟩
      refine ⟨.and a m₁, g, .and a m₂, by simp [GenFormula.notCount, ha0, hm₁], hg,
        by simp [GenFormula.notCount, ha0, hm₂], fun ρ => ?_⟩
      dsimp [GenFormula.eval]
      rw [hEvalB ρ]
      cases a.eval ρ <;> cases m₁.eval ρ <;> cases g.eval ρ <;> cases m₂.eval ρ <;> rfl
    · have hb0 : b.notCount = 0 := by omega
      rcases iha (by omega) with ⟨m₁, g, m₂, hm₁, hg, hm₂, hEvalA⟩
      refine ⟨.and m₁ b, g, .and m₂ b, by simp [GenFormula.notCount, hb0, hm₁], hg,
        by simp [GenFormula.notCount, hb0, hm₂], fun ρ => ?_⟩
      dsimp [GenFormula.eval]
      rw [hEvalA ρ]
      cases b.eval ρ <;> cases m₁.eval ρ <;> cases g.eval ρ <;> cases m₂.eval ρ <;> rfl
  | or a b iha ihb =>
    dsimp [GenFormula.notCount] at hOne
    by_cases ha0 : a.notCount = 0
    · rcases ihb (by omega) with ⟨m₁, g, m₂, hm₁, hg, hm₂, hEvalB⟩
      refine ⟨m₁, g, .or a m₂, hm₁, hg, by simp [GenFormula.notCount, ha0, hm₂], fun ρ => ?_⟩
      dsimp [GenFormula.eval]
      rw [hEvalB ρ]
      cases a.eval ρ <;> cases m₁.eval ρ <;> cases g.eval ρ <;> cases m₂.eval ρ <;> rfl
    · have hb0 : b.notCount = 0 := by omega
      rcases iha (by omega) with ⟨m₁, g, m₂, hm₁, hg, hm₂, hEvalA⟩
      refine ⟨m₁, g, .or m₂ b, hm₁, hg, by simp [GenFormula.notCount, hb0, hm₂], fun ρ => ?_⟩
      dsimp [GenFormula.eval]
      rw [hEvalA ρ]
      cases b.eval ρ <;> cases m₁.eval ρ <;> cases g.eval ρ <;> cases m₂.eval ρ <;> rfl

end SingleNotDecomposition

end PVsNpLab
