import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import PVsNpLab.SuperlinearDischarge

/-!
# Block-Gadget Adaptive Gate Elimination & Two-Sided Sparse CFI Kernels (Track B)

Builds directly on `PVsNpLab.SuperlinearDischarge` and `PVsNpLab.SuperlinearCutTrigger`:

## 1. Multi-Variable Block Restriction (`MultiVariableBlockRestriction`)
- `blockToPartial` / `restrictBlock`: freezes any finite variable block `S : Finset α`
  onto `GenDAG`s via `GenDAG.restrict`, proving `restrictBlock_wireFn`, variable removal
  (`restrictBlock_varsFinset_subset` / `restrictBlock_varsFinset_disjoint`), and promise transfer
  (`separatesPromise_restrictBlock`).

## 2. Promise-Level Block Gate-Elimination Lower Bound (`PromiseBlockGateElimination`)
- `promise_block_gate_elimination_lower_bound`: extends adaptive gate elimination from total
  functions to **promise separation** (`SeparatesPromise C Y N`) under multi-variable block
  reductions removing `Δ_block` gates per block of width `≤ k`.
- `block_ge_discharges_linear_frontier` & `block_ge_rounds_above_six_threshold`: feeds block
  elimination `(k, Δ_block)` with `k * (C₀ + 1) < Δ_block` across `≥ N / k` residual rounds directly
  into `linear_hash_polylog_kernel_reduces_trigger` (`SuperlinearDischarge.lean`), discharging
  `SuperlinearTriggerCondition B` and `¬ InPPoly B.m (compressedKernelFamily B)` past the
  `6N` (`C₀ = 5`) linear threshold.

## 3. Concrete Two-Sided Sparse `CFI`-Orbit Promise Family (`TwoSidedSparseCFIPromise`)
- Constructs an explicit `PromiseFamily` `twoSidedCFIPromise` formed by canonical (even-weight)
  vs. twisted (odd-weight) `Equiv.Perm (Fin (vCount n))`-orbits on `Fin (ambientLen n) → Bool`.
- Proves exact disjointness (`twoSidedCFI_disjoint`), nonemptiness (`twoSidedCFI_nonempty`),
  and exact two-sided factorial sparsity bounds (`YES.card ≤ (vCount n)!`, `NO.card ≤ (vCount n)!`).
- Proves via pure elementary `ℕ` arithmetic (`pow_le_two_pow_eventually`,
  `twoSidedCFI_factorial_sq_lt_kernel`) that for `vCount n = n` and `ambientLen n = 2 ^ n`,
  kernel width `m n := 2 * n * n + 1 = O((log₂ N)²)` satisfies BOTH two-sided collision capacity
  `(vCount n)! * (vCount n)! < 2 ^ m n` AND sub-polynomial growth `(m n)^c + c ≤ 2 ^ n`.
-/

namespace PVsNpLab

section MultiVariableBlockRestriction

/-- Convert a finite block assignment on `S : Finset α` into an `Option Bool` partial assignment. -/
def blockToPartial {α : Type*} [DecidableEq α] (S : Finset α) (val : α → Bool) :
    α → Option Bool :=
  fun a => if a ∈ S then some (val a) else none

/-- Simultaneously freeze all input variables in block `S` inside an unrestricted `GenDAG`. -/
def restrictBlock {α : Type*} [DecidableEq α] (S : Finset α) (val : α → Bool)
    (C : List (GenGate α)) : List (GenGate α) :=
  GenDAG.restrict (blockToPartial S val) C

@[simp]
theorem restrictBlock_length {α : Type*} [DecidableEq α] (S : Finset α) (val : α → Bool)
    (C : List (GenGate α)) :
    (restrictBlock S val C).length = C.length :=
  genDAG_restrict_length _ C

theorem blockToPartial_restrictEnv {α : Type*} [DecidableEq α] (S : Finset α)
    (val ρ : α → Bool) (a : α) :
    restrictEnv (blockToPartial S val) ρ a = if a ∈ S then val a else ρ a := by
  by_cases ha : a ∈ S <;> simp [restrictEnv, blockToPartial, ha]

theorem restrictBlock_wireFn {α : Type*} [DecidableEq α] (S : Finset α) (val : α → Bool)
    (C : List (GenGate α)) (k : ℕ) (ρ : α → Bool) :
    GenDAG.wireFn (restrictBlock S val C) k ρ =
      GenDAG.wireFn C k (restrictEnv (blockToPartial S val) ρ) :=
  genDAG_restrict_wireFn _ C k ρ

/-- Freezing block `S` deletes EVERY variable in `S` from `GenDAG.varsFinset`. -/
theorem restrictBlock_varsFinset_subset {α : Type*} [DecidableEq α]
    (S : Finset α) (val : α → Bool) (C : List (GenGate α)) :
    GenDAG.varsFinset (restrictBlock S val C) ⊆ GenDAG.varsFinset C \ S := by
  induction C with
  | nil => simp [restrictBlock, GenDAG.restrict, GenDAG.varsFinset]
  | cons g gs ih =>
    cases g with
    | const _ =>
      simpa [restrictBlock, GenDAG.restrict, GenGate.restrict, GenDAG.varsFinset] using ih
    | var x =>
      by_cases hx : x ∈ S
      · intro y hy
        simp only [restrictBlock, GenDAG.restrict, GenGate.restrict, blockToPartial, hx,
          ↓reduceIte, List.map_cons, GenDAG.varsFinset] at hy
        have hySub := Finset.mem_sdiff.mp (ih hy)
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hySub.1, hySub.2⟩
      · intro y hy
        simp only [restrictBlock, GenDAG.restrict, GenGate.restrict, blockToPartial, hx,
          ↓reduceIte, List.map_cons, GenDAG.varsFinset] at hy
        rcases Finset.mem_insert.mp hy with rfl | hyTail
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, hx⟩
        · have hySub := Finset.mem_sdiff.mp (ih hyTail)
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hySub.1, hySub.2⟩
    | not _ => simpa [restrictBlock, GenDAG.restrict, GenGate.restrict, GenDAG.varsFinset] using ih
    | and _ _ =>
      simpa [restrictBlock, GenDAG.restrict, GenGate.restrict, GenDAG.varsFinset] using ih
    | or _ _ => simpa [restrictBlock, GenDAG.restrict, GenGate.restrict, GenDAG.varsFinset] using ih

theorem restrictBlock_varsFinset_disjoint {α : Type*} [DecidableEq α]
    (S : Finset α) (val : α → Bool) (C : List (GenGate α)) :
    Disjoint (GenDAG.varsFinset (restrictBlock S val C)) S :=
  Finset.disjoint_left.mpr fun _ ha =>
    (Finset.mem_sdiff.mp (restrictBlock_varsFinset_subset S val C ha)).2

/-- If `C` separates `(Y, N)` and block restriction maps `(Y', N')` into `(Y, N)`,
    then `restrictBlock S val C` cleanly separates `(Y', N')`. -/
theorem separatesPromise_restrictBlock {α : Type*} [DecidableEq α]
    (S : Finset α) (val : α → Bool) (C : List (GenGate α))
    (Y N Y' N' : Finset (α → Bool))
    (hSep : SeparatesPromise C Y N)
    (hMapY : ∀ ρ ∈ Y', restrictEnv (blockToPartial S val) ρ ∈ Y)
    (hMapN : ∀ ρ ∈ N', restrictEnv (blockToPartial S val) ρ ∈ N) :
    SeparatesPromise (restrictBlock S val C) Y' N' := by
  refine ⟨fun ρ hρ => ?_, fun ρ hρ => ?_⟩
  · rw [restrictBlock_wireFn]
    exact hSep.1 _ (hMapY ρ hρ)
  · rw [restrictBlock_wireFn]
    exact hSep.2 _ (hMapN ρ hρ)

end MultiVariableBlockRestriction

section PromiseBlockGateElimination

/-- **Promise-Level Multi-Variable Block Gate Elimination:**
    For any promise invariant `BlockInv : ℕ → Finset (α → Bool) → Finset (α → Bool) → Prop`
    and DAG complexity measure `Φ`, if round `r + 1` guarantees a block `S` (`S.card ≤ blockWidth`)
    whose elimination leaves residual `(Y', N')` and residual DAG `C'` separating `(Y', N')` with
    `BlockInv r Y' N'` and `Φ C' + stepDelta ≤ Φ C`, then EVERY separator `C` at round `t`
    requires `t * stepDelta ≤ Φ C`. -/
theorem promise_block_gate_elimination_lower_bound {α : Type*}
    (Φ : List (GenGate α) → ℕ)
    (BlockInv : ℕ → Finset (α → Bool) → Finset (α → Bool) → Prop)
    (blockWidth stepDelta : ℕ)
    (hStep : ∀ r (C : List (GenGate α)) (Y N : Finset (α → Bool)),
      SeparatesPromise C Y N → BlockInv (r + 1) Y N →
      ∃ (S : Finset α) (_val : α → Bool) (Y' N' : Finset (α → Bool)) (C' : List (GenGate α)),
        S.card ≤ blockWidth ∧
        SeparatesPromise C' Y' N' ∧
        BlockInv r Y' N' ∧
        Φ C' + stepDelta ≤ Φ C) :
    ∀ t (C : List (GenGate α)) (Y N : Finset (α → Bool)),
      SeparatesPromise C Y N → BlockInv t Y N → t * stepDelta ≤ Φ C := by
  intro t
  induction t with
  | zero => intro _ _ _ _ _; simp
  | succ r ih =>
    intro C Y N hSep hInv
    rcases hStep r C Y N hSep hInv with ⟨_, _, Y', N', C', _, hSep', hInv', hDrop⟩
    have hSub := ih C' Y' N' hSep' hInv'
    calc
      (r + 1) * stepDelta = r * stepDelta + stepDelta := Nat.succ_mul r stepDelta
      _ ≤ Φ C' + stepDelta := Nat.add_le_add_right hSub stepDelta
      _ ≤ Φ C := hDrop

/-- Helper arithmetic check showing how `blockWidth * (C₀ + 1) < stepDelta` over `≥ N / k`
    rounds beats the linear `(C₀ + 1) * N` gate threshold (`e.g. k = 3, Δ = 19 > 18`). -/
theorem block_ge_rounds_above_threshold (C₀ blockWidth stepDelta rounds Nval : ℕ)
    (hPosN : 0 < Nval)
    (hCov : Nval ≤ rounds * blockWidth)
    (hRate : blockWidth * (C₀ + 1) < stepDelta) :
    (C₀ + 1) * Nval < rounds * stepDelta := by
  have hPosRounds : 0 < rounds := by
    by_contra hZero
    have hr0 : rounds = 0 := by omega
    rw [hr0, zero_mul] at hCov
    omega
  have hMul1 : (C₀ + 1) * Nval ≤ rounds * (blockWidth * (C₀ + 1)) := by
    calc
      (C₀ + 1) * Nval ≤ (C₀ + 1) * (rounds * blockWidth) := Nat.mul_le_mul_left _ hCov
      _ = rounds * (blockWidth * (C₀ + 1)) := by ring
  have hMul2 : rounds * (blockWidth * (C₀ + 1)) < rounds * stepDelta :=
    Nat.mul_lt_mul_of_pos_left hRate hPosRounds
  exact lt_of_le_of_lt hMul1 hMul2

/-- **Block Gate Elimination Discharges Linear `P/poly` Frontier:**
    Combines `promise_block_gate_elimination_lower_bound` (measuring `Φ = List.length`) with
    `linear_hash_polylog_kernel_reduces_trigger` (`SuperlinearDischarge.lean`): if `B` uses an
    `O(N)` non-local hash (`s_hash n ≤ C₀ * N n`, `m` subpolynomial) and block elimination yields
    `stepDelta > blockWidth * (C₀ + 1)` across `rounds n` with `N n ≤ rounds n * blockWidth`,
    then `SuperlinearTriggerCondition B` holds and `¬ InPPoly B.m (compressedKernelFamily B)`. -/
theorem block_ge_discharges_linear_frontier {α : ℕ → Type*}
    (B : DistinguisherBundle α)
    (N rounds : ℕ → ℕ) (C₀ blockWidth stepDelta : ℕ)
    (BlockInv : ∀ n, ℕ → Finset (α n → Bool) → Finset (α n → Bool) → Prop)
    (hHashLin : ∀ n ≥ B.N₀, B.s_hash n ≤ C₀ * N n)
    (hSubPolyM : ∀ c : ℕ, ∃ N_c : ℕ, ∀ n ≥ N_c, (B.m n) ^ c + c ≤ N n)
    (hRate : blockWidth * (C₀ + 1) < stepDelta)
    (hStepAll : ∀ n ≥ B.N₀, ∀ r (C : List (GenGate (α n))) (Y L_no : Finset (α n → Bool)),
      SeparatesPromise C Y L_no → BlockInv n (r + 1) Y L_no →
      ∃ (S : Finset (α n)) (_val : α n → Bool) (Y' N' : Finset (α n → Bool))
        (C' : List (GenGate (α n))),
        S.card ≤ blockWidth ∧
        SeparatesPromise C' Y' N' ∧
        BlockInv n r Y' N' ∧
        C'.length + stepDelta ≤ C.length)
    (hScale : ∀ M : ℕ, ∃ n ≥ max B.N₀ M,
      0 < N n ∧ N n ≤ rounds n * blockWidth ∧
      BlockInv n (rounds n) (B.Q.YES n) (B.Q.NO n)) :
    SuperlinearTriggerCondition B ∧ ¬ InPPoly B.m (compressedKernelFamily B) := by
  refine linear_hash_polylog_kernel_reduces_trigger B N C₀ hHashLin hSubPolyM ?_
  intro M
  rcases hScale M with ⟨n, hn, hPosN, hCov, hInv⟩
  refine ⟨n, hn, fun C hSep => ?_⟩
  have hn0 : n ≥ B.N₀ := le_trans (le_max_left _ _) hn
  have hGE : rounds n * stepDelta ≤ C.length :=
    promise_block_gate_elimination_lower_bound List.length (BlockInv n) blockWidth stepDelta
      (hStepAll n hn0) (rounds n) C (B.Q.YES n) (B.Q.NO n) hSep hInv
  have hStrict := block_ge_rounds_above_threshold C₀ blockWidth stepDelta (rounds n) (N n)
    hPosN hCov hRate
  exact lt_of_lt_of_le hStrict hGE

end PromiseBlockGateElimination

section TwoSidedSparseCFIPromise

/-- Total Hamming weight (number of `true` wires) of an assignment `ρ : α → Bool`. -/
def hammingWeight {α : Type*} [Fintype α] (ρ : α → Bool) : ℕ :=
  (Finset.univ.filter (fun a : α => ρ a = true)).card

/-- Coordinate permutations preserve Hamming weight identically. -/
theorem hammingWeight_comp_perm {α : Type*} [Fintype α]
    (τ : Equiv.Perm α) (ρ : α → Bool) :
    hammingWeight (fun a => ρ (τ a)) = hammingWeight ρ := by
  unfold hammingWeight
  refine Finset.card_bij (fun a _ => τ a) ?_ ?_ ?_
  · intro a ha
    simpa using ha
  · intro a₁ _ a₂ _ hEq
    exact τ.injective hEq
  · intro b hb
    refine ⟨τ.symm b, ?_, by simp⟩
    simpa using hb

/-- **Concrete Two-Sided Sparse Canonical vs. Twisted CFI-Orbit Promise Family:**
    Given vertex count `vCount n`, ambient dimension `ambientLen n`, a vertex-permutation action
    `coordAct n : Equiv.Perm (Fin (vCount n)) → Equiv.Perm (Fin (ambientLen n))`, and even/odd
    Hamming-weight base seeds (`seedCan`, `seedTw`), constructs the exact `PromiseFamily` whose
    `YES n` and `NO n` sets are the vertex-symmetry orbits of `seedCan n` and `seedTw n`. -/
noncomputable def twoSidedCFIPromise
    (vCount ambientLen : ℕ → ℕ)
    (coordAct : ∀ n, Equiv.Perm (Fin (vCount n)) → Equiv.Perm (Fin (ambientLen n)))
    (seedCan seedTw : ∀ n, Fin (ambientLen n) → Bool)
    (hEven : ∀ n, hammingWeight (seedCan n) % 2 = 0)
    (hOdd : ∀ n, hammingWeight (seedTw n) % 2 = 1) :
    PromiseFamily (fun n => Fin (ambientLen n)) where
  YES n := by
    classical
    exact Finset.univ.image (fun π : Equiv.Perm (Fin (vCount n)) =>
      fun i : Fin (ambientLen n) => seedCan n ((coordAct n π) i))
  NO n := by
    classical
    exact Finset.univ.image (fun π : Equiv.Perm (Fin (vCount n)) =>
      fun i : Fin (ambientLen n) => seedTw n ((coordAct n π) i))
  disj n := by
    classical
    rw [Finset.disjoint_left]
    intro ρ hY hN
    rcases Finset.mem_image.mp hY with ⟨π₁, _, hEqY⟩
    rcases Finset.mem_image.mp hN with ⟨π₂, _, hEqN⟩
    have hW1 : hammingWeight ρ = hammingWeight (seedCan n) := by
      rw [← hEqY]
      exact hammingWeight_comp_perm (coordAct n π₁) (seedCan n)
    have hW2 : hammingWeight ρ = hammingWeight (seedTw n) := by
      rw [← hEqN]
      exact hammingWeight_comp_perm (coordAct n π₂) (seedTw n)
    have hP1 := hEven n
    have hP2 := hOdd n
    omega

theorem twoSidedCFI_nonempty
    (vCount ambientLen : ℕ → ℕ)
    (coordAct : ∀ n, Equiv.Perm (Fin (vCount n)) → Equiv.Perm (Fin (ambientLen n)))
    (seedCan seedTw : ∀ n, Fin (ambientLen n) → Bool)
    (hEven : ∀ n, hammingWeight (seedCan n) % 2 = 0)
    (hOdd : ∀ n, hammingWeight (seedTw n) % 2 = 1) (n : ℕ) :
    ((twoSidedCFIPromise vCount ambientLen coordAct seedCan seedTw
        hEven hOdd).YES n).Nonempty ∧
      ((twoSidedCFIPromise vCount ambientLen coordAct seedCan seedTw
        hEven hOdd).NO n).Nonempty := by
  classical
  refine ⟨⟨_, Finset.mem_image.mpr ⟨Equiv.refl _, Finset.mem_univ _, rfl⟩⟩,
    ⟨_, Finset.mem_image.mpr ⟨Equiv.refl _, Finset.mem_univ _, rfl⟩⟩⟩

/-- **Two-Sided `(vCount n)!` Sparsity Bound:** Both `YES n` and `NO n` inside
    `twoSidedCFIPromise` have cardinality at most `(vCount n)!`, satisfying
    `two_sided_sparsity_forced_by_collision_density` whenever `((vCount n)!)^2 < 2 ^ m n`. -/
theorem twoSidedCFI_card_le_factorial
    (vCount ambientLen : ℕ → ℕ)
    (coordAct : ∀ n, Equiv.Perm (Fin (vCount n)) → Equiv.Perm (Fin (ambientLen n)))
    (seedCan seedTw : ∀ n, Fin (ambientLen n) → Bool)
    (hEven : ∀ n, hammingWeight (seedCan n) % 2 = 0)
    (hOdd : ∀ n, hammingWeight (seedTw n) % 2 = 1) (n : ℕ) :
    ((twoSidedCFIPromise vCount ambientLen coordAct seedCan seedTw hEven hOdd).YES n).card ≤
        Nat.factorial (vCount n) ∧
      ((twoSidedCFIPromise vCount ambientLen coordAct seedCan seedTw hEven hOdd).NO n).card ≤
        Nat.factorial (vCount n) := by
  classical
  have hCardPerm : Fintype.card (Equiv.Perm (Fin (vCount n))) = Nat.factorial (vCount n) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  refine ⟨?_, ?_⟩
  · calc
      ((twoSidedCFIPromise vCount ambientLen coordAct seedCan seedTw hEven hOdd).YES n).card
          ≤ (Finset.univ : Finset (Equiv.Perm (Fin (vCount n)))).card := Finset.card_image_le
      _ = Nat.factorial (vCount n) := by rw [Finset.card_univ, hCardPerm]
  · calc
      ((twoSidedCFIPromise vCount ambientLen coordAct seedCan seedTw hEven hOdd).NO n).card
          ≤ (Finset.univ : Finset (Equiv.Perm (Fin (vCount n)))).card := Finset.card_image_le
      _ = Nat.factorial (vCount n) := by rw [Finset.card_univ, hCardPerm]

/-- Elementary `ℕ` proof that `2 ^ n` eventually dominates any polynomial `n ^ k`. -/
theorem pow_le_two_pow_eventually (k : ℕ) : ∃ N₀ : ℕ, ∀ n ≥ N₀, n ^ k ≤ 2 ^ n := by
  let t : ℕ := k + 1
  refine ⟨t * (2 * t * k + 1), fun n hn => ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    simp [Nat.one_le_two_pow]
  · let q : ℕ := n / t
    have hqGe : 2 * t * k + 1 ≤ q := by
      dsimp [q]
      exact Nat.le_div_iff_mul_le (Nat.succ_pos k) |>.mpr (by simpa [Nat.mul_comm] using hn)
    have hqPos : 1 ≤ q := by omega
    have hModLt : n % t < t := Nat.mod_lt n (Nat.succ_pos k)
    have hnLe : n ≤ 2 * t * q := by
      have hDivMod : t * q + n % t = n := Nat.div_add_mod n t
      have hTLe : t ≤ t * q := Nat.le_mul_of_pos_right t hqPos
      calc
        n = t * q + n % t := hDivMod.symm
        _ ≤ t * q + t := by omega
        _ ≤ t * q + t * q := Nat.add_le_add_left hTLe _
        _ = 2 * t * q := by ring
    have hqPow : q ^ k ≤ 2 ^ (k * q) := by
      have hLt : q < 2 ^ q := Nat.lt_two_pow_self
      calc
        q ^ k ≤ (2 ^ q) ^ k := Nat.pow_le_pow_left hLt.le k
        _ = 2 ^ (q * k) := (Nat.pow_mul 2 q k).symm
        _ = 2 ^ (k * q) := by rw [Nat.mul_comm]
    have hConstPow : (2 * t) ^ k ≤ 2 ^ q := by
      have hLt : 2 * t < 2 ^ (2 * t) := Nat.lt_two_pow_self
      calc
        (2 * t) ^ k ≤ (2 ^ (2 * t)) ^ k := Nat.pow_le_pow_left hLt.le k
        _ = 2 ^ (2 * t * k) := (Nat.pow_mul 2 (2 * t) k).symm
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      n ^ k ≤ (2 * t * q) ^ k := Nat.pow_le_pow_left hnLe k
      _ = (2 * t) ^ k * q ^ k := Nat.mul_pow (2 * t) q k
      _ ≤ 2 ^ q * 2 ^ (k * q) := Nat.mul_le_mul hConstPow hqPow
      _ = 2 ^ (t * q) := by
            rw [← Nat.pow_add]
            congr 1
            dsimp [t]
            ring
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le n t)

/-- **Two-Sided `2^{o(N)}` Density & Polylog Kernel Width (`N = 2^n`, `v = n`, `m = 2n² + 1`):**
    1. Both `|YES|` and `|NO|` are bounded by `n!`, with `(n!)² < 2 ^ (2 * n * n + 1)`.
    2. For every polynomial degree `c`, `(2 * n * n + 1)^c + c ≤ 2 ^ n` eventually, directly
       discharging `hSubPolyM` in `block_ge_discharges_linear_frontier`. -/
theorem twoSidedCFI_polylog_kernel_bounds :
    (∀ n : ℕ, Nat.factorial n * Nat.factorial n < 2 ^ (2 * n * n + 1)) ∧
      (∀ c : ℕ, ∃ N_c : ℕ, ∀ n ≥ N_c, (2 * n * n + 1) ^ c + c ≤ 2 ^ n) := by
  refine ⟨fun n => ?_, fun c => ?_⟩
  · have hFact : Nat.factorial n ≤ n ^ n := Nat.factorial_le_pow n
    have hPow : n ^ n ≤ 2 ^ (n * n) := by
      have hLt : n < 2 ^ n := Nat.lt_two_pow_self
      calc
        n ^ n ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left hLt.le n
        _ = 2 ^ (n * n) := (Nat.pow_mul 2 n n).symm
    have hLe : Nat.factorial n * Nat.factorial n ≤ 2 ^ (2 * n * n) := by
      calc
        Nat.factorial n * Nat.factorial n
            ≤ 2 ^ (n * n) * 2 ^ (n * n) := Nat.mul_le_mul (hFact.trans hPow) (hFact.trans hPow)
        _ = 2 ^ (n * n + n * n) := (Nat.pow_add 2 (n * n) (n * n)).symm
        _ = 2 ^ (2 * n * n) := by congr 1; ring
    have hStrict : 2 ^ (2 * n * n) < 2 ^ (2 * n * n + 1) := by
      rw [Nat.pow_succ]
      have hPos : 0 < 2 ^ (2 * n * n) := Nat.two_pow_pos _
      omega
    exact lt_of_le_of_lt hLe hStrict
  · rcases pow_le_two_pow_eventually (3 * c + 1) with ⟨M, hM⟩
    refine ⟨max M (max 3 c), fun n hn => ?_⟩
    have hnM : M ≤ n := le_trans (le_max_left _ _) hn
    have hn3 : 3 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hnc : c ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    have hBase : 2 * n * n + 1 ≤ n ^ 3 := by
      have h3 : 3 * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right (n * n) hn3
      have hSq : 1 ≤ n * n := by nlinarith
      have hRearr : 2 * n * n + 1 = 2 * (n * n) + 1 := by ring
      calc
        2 * n * n + 1 = 2 * (n * n) + 1 := hRearr
        _ ≤ 2 * (n * n) + n * n := Nat.add_le_add_left hSq _
        _ = 3 * (n * n) := by ring
        _ ≤ n * (n * n) := h3
        _ = n ^ 3 := by ring
    have hPow1 : (2 * n * n + 1) ^ c ≤ n ^ (3 * c) := by
      calc
        (2 * n * n + 1) ^ c ≤ (n ^ 3) ^ c := Nat.pow_le_pow_left hBase c
        _ = n ^ (3 * c) := (Nat.pow_mul n 3 c).symm
    have hCLt : c ≤ n ^ (3 * c) := by
      by_cases hc0 : c = 0
      · subst hc0; simp
      · exact le_trans hnc (Nat.le_self_pow (by omega) n)
    have hSum : (2 * n * n + 1) ^ c + c ≤ 2 * n ^ (3 * c) := by omega
    have hMul : 2 * n ^ (3 * c) ≤ n ^ (3 * c + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (n ^ (3 * c)) n]
      exact Nat.mul_le_mul_right _ (by omega)
    exact (hSum.trans hMul).trans (hM n hnM)

end TwoSidedSparseCFIPromise

end PVsNpLab
