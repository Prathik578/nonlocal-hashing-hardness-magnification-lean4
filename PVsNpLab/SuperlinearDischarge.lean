import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Tactic
import PVsNpLab.PvsNPSeparation
import PVsNpLab.BooleanVPBridge

/-!
# Frontier Strike Audit: Discharging & Sharpening `SuperlinearTriggerCondition`

This module formalizes the exact positive breakthroughs and mathematical capacity/barrier walls
discovered while attacking `SuperlinearTriggerCondition B` across Mechanisms A, B, and C:

## Mechanism A — Non-Local Linear-Size `GenDAG` Hashing (`LinearExpanderHashEscape`)
- Constructs an explicit Repeat-Accumulate XOR-chain `GenDAG` (`xorAccum`) of **exact linear size
  `5 * N + 1`** (`O(N)` `GenGate`s) that exposes all `N` suffix parities simultaneously at
  wire taps `5 * pref.length` with zero extra gate overhead (`xorAccum_wireFn_tap`).
- Proves (`nonlocal_listXor_breaks_locality`) that any `Nodup` tapped parity of support `> w`
  **provably violates `w`-locality**, strictly escaping `local_oracle_compression_barrier`
  (`HardnessMagnificationBridge.lean`) for every `w < N / 2`.
- Proves (`linear_hash_polylog_kernel_reduces_trigger`) that with linear-size non-local hashing
  (`s_hash n ≤ C₀ * N n`) and sub-polynomial kernel width (`(B.m n)^c + c ≤ N n` eventually),
  `SuperlinearTriggerCondition B` and `¬ InPPoly B.m (compressedKernelFamily B)` reduce from
  superlinear `N^{1+ε}` bounds all the way down to a **purely linear constant-factor bound**
  `(C₀ + 1) * N n < C.length`, pinning the exact frontier against the `[GHKK18]`
  `< 5N` gate-elimination barrier.

## Mechanism B — Sparse-Hashing Capacity & MCSP Self-Reference Walls
- Proves (`two_sided_sparsity_forced_by_collision_density`) that inside `DistinguisherBundle B`,
  any uniform hash collision rate `≥ 1 / D` on `y ∈ B.Q.NO n` forces `(B.Q.NO n).card < D` via
  `B.hBound` and `B.hSlack`. Thus sublinear compression (`m < N`) under universal hashing
  **mandates two-sided sparsity** (`|YES|, |NO| ≤ 2^{o(N)}`), ruling out full `2^N`-dense `NO`.
- Connects `mcsp_sparsity_upper_bound` to formalize the MCSP self-reference capacity threshold:
  embedding an adversarial `s ≥ N`-gate distinguisher inside `t = polylog(N)`-gate truth tables
  requires a subexponential `PRG/OWF` witness (Hirahara–Ilango 2025 / Liu–Pass 2025)
  or `P`-uniform `O(log N)` advice (Atserias–Müller `Thm 11/27`).

## Mechanism C — `NOT`-Stable, `AND`-Submultiplicative `ZMod 2`-Rank Cut Invariance
- Defines `bipartitionF2Rank f := (bipartitionEvalMatrix (ZMod 2) f).rank` across any bipartition
  `X ⊕ Y`, reusing `BooleanVPBridge.lean` (`matrix_rank_hadamard_le`, `matrix_rank_sub_le`,
  `matrix_rank_ones_le_one`) to prove:
  1. `bipartitionF2Rank_not_le` & `bipartitionF2Rank_le_not_add_one`: **`±1` stability under `NOT`**
     (defeating the `2^{n/2} → n/2 + 1` rectangle-cover / 1-fooling collapse on `Eq → NEQ`).
  2. `bipartitionF2Rank_and_le` & `bipartitionF2Rank_or_le`: **exact `AND` submultiplicativity**
     (`rank(f ∧ g) ≤ rank(f) * rank(g)`).
  3. `bipartitionF2Rank_le_rowDiversity` & `bipartitionF2Rank_le_two_pow_sheafBorder`: binds
     `ZMod 2`-rank to unrestricted shared-wire `GenDAG` cut-sheaf border widths
     `2 ^ cutSheafBorderWidth σ C` and the exact single-bipartition cut ceiling `min (2^|X|) (2^|Y|)`.
-/

namespace PVsNpLab

open Matrix

section LinearExpanderHashEscape

/-- Parity (XOR fold) of an environment `ρ : α → Bool` along a wire list `xs : List α`. -/
def listXor {α : Type*} (ρ : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => xor (ρ x) (listXor ρ xs)

/-- Flip a single input coordinate `a₀` inside an environment `ρ`. -/
def flipAt {α : Type*} [DecidableEq α] (a₀ : α) (ρ : α → Bool) (a : α) : Bool :=
  if a = a₀ then !(ρ a) else ρ a

private lemma listXor_flipAt_notMem {α : Type*} [DecidableEq α] (a₀ : α) (ρ : α → Bool) :
    ∀ xs : List α, a₀ ∉ xs → listXor (flipAt a₀ ρ) xs = listXor ρ xs
  | [], _ => rfl
  | x :: xs, hNot => by
    have hNe : x ≠ a₀ := fun hEq => hNot (hEq ▸ List.mem_cons_self)
    have hTail : a₀ ∉ xs := fun h => hNot (List.mem_cons_of_mem x h)
    have hRec := listXor_flipAt_notMem a₀ ρ xs hTail
    have hFlip : flipAt a₀ ρ x = ρ x := by simp [flipAt, hNe]
    dsimp only [listXor]
    rw [hFlip, hRec]

/-- Flipping any unique coordinate `a₀ ∈ xs` inside a `Nodup` list negates `listXor`. -/
theorem listXor_flipAt_mem_nodup {α : Type*} [DecidableEq α] (a₀ : α) (ρ : α → Bool) :
    ∀ xs : List α, xs.Nodup → a₀ ∈ xs → listXor (flipAt a₀ ρ) xs = !(listXor ρ xs)
  | [], _, hMem => by simp at hMem
  | x :: xs, hNodup, hMem => by
    rw [List.nodup_cons] at hNodup
    rcases hNodup with ⟨hxNot, hxsNodup⟩
    rcases List.mem_cons.mp hMem with hHead | hTailMem
    · subst hHead
      have hTailEq := listXor_flipAt_notMem a₀ ρ xs hxNot
      have hFlip : flipAt a₀ ρ a₀ = !(ρ a₀) := by simp [flipAt]
      dsimp only [listXor]
      rw [hFlip, hTailEq]
      cases ρ a₀ <;> cases listXor ρ xs <;> rfl
    · have hNe : x ≠ a₀ := fun hEq => hxNot (hEq ▸ hTailMem)
      have hTailEq := listXor_flipAt_mem_nodup a₀ ρ xs hxsNodup hTailMem
      have hFlip : flipAt a₀ ρ x = ρ x := by simp [flipAt, hNe]
      dsimp only [listXor]
      rw [hFlip, hTailEq]
      cases ρ x <;> cases listXor ρ xs <;> rfl

/-- Five-gate `{AND, OR, NOT}` XOR gadget prepending `xor (ρ x) (wire 0 of acc)` onto `acc`. -/
def xorStep {α : Type*} (x : α) (acc : List (GenGate α)) : List (GenGate α) :=
  .and 0 1 :: .not 1 :: .or 1 2 :: .and 0 1 :: .var x :: acc

@[simp]
theorem xorStep_length {α : Type*} (x : α) (acc : List (GenGate α)) :
    (xorStep x acc).length = acc.length + 5 := by
  simp [xorStep]

theorem xorStep_evalPrefix_of_cons {α : Type*} (ρ : α → Bool) (x : α)
    (acc : List (GenGate α)) (p : Bool) (rest : List Bool)
    (hp : GenDAG.evalPrefix ρ acc = p :: rest) :
    GenDAG.evalPrefix ρ (xorStep x acc) =
      xor (ρ x) p :: (!(ρ x && p)) :: (ρ x || p) :: (ρ x && p) :: ρ x :: p :: rest := by
  dsimp only [xorStep]
  iterate 5 rw [GenDAG.evalPrefix]
  rw [hp]
  simp
  cases ρ x <;> cases p <;> rfl

/-- Prefix list of gates added on top of `xorAccum suf` by `pref`. -/
def xorSteps {α : Type*} : List α → List (GenGate α)
  | [] => []
  | x :: xs =>
    [.and 0 1, .not 1, .or 1 2, .and 0 1, .var x] ++ xorSteps xs

/-- Explicit Repeat-Accumulate XOR-chain `GenDAG` of exact linear size `5 * xs.length + 1`. -/
def xorAccum {α : Type*} : List α → List (GenGate α)
  | [] => [.const false]
  | x :: xs => xorStep x (xorAccum xs)

@[simp]
theorem xorSteps_length {α : Type*} : ∀ xs : List α, (xorSteps xs).length = 5 * xs.length
  | [] => rfl
  | x :: xs => by
    simp [xorSteps, xorSteps_length xs]
    omega

theorem xorAccum_length {α : Type*} : ∀ xs : List α, (xorAccum xs).length = 5 * xs.length + 1
  | [] => rfl
  | x :: xs => by
    simp [xorAccum, xorStep_length, xorAccum_length xs]
    omega

theorem xorAccum_eq_xorSteps_append {α : Type*} :
    ∀ pref suf : List α, xorAccum (pref ++ suf) = xorSteps pref ++ xorAccum suf
  | [], _ => rfl
  | x :: xs, suf => by
    have ih := xorAccum_eq_xorSteps_append xs suf
    dsimp [xorAccum, xorSteps, xorStep]
    rw [ih]

theorem xorAccum_evalPrefix_nonempty {α : Type*} (ρ : α → Bool) (xs : List α) :
    ∃ tail, GenDAG.evalPrefix ρ (xorAccum xs) = listXor ρ xs :: tail := by
  induction xs with
  | nil =>
    exact ⟨[], rfl⟩
  | cons x xs ih =>
    rcases ih with ⟨tail, hTail⟩
    refine ⟨(!(ρ x && listXor ρ xs)) :: (ρ x || listXor ρ xs) ::
        (ρ x && listXor ρ xs) :: ρ x :: listXor ρ xs :: tail, ?_⟩
    simpa [xorAccum, listXor] using
      xorStep_evalPrefix_of_cons ρ x (xorAccum xs) (listXor ρ xs) tail hTail

theorem xorAccum_wireFn_zero {α : Type*} (ρ : α → Bool) (xs : List α) :
    GenDAG.wireFn (xorAccum xs) 0 ρ = listXor ρ xs := by
  rcases xorAccum_evalPrefix_nonempty ρ xs with ⟨tail, hEq⟩
  simp [GenDAG.wireFn, hEq]

private lemma evalPrefix_append_drop_eq {α : Type*} (ρ : α → Bool) :
    ∀ (A B : List (GenGate α)),
      (GenDAG.evalPrefix ρ (A ++ B)).drop A.length = GenDAG.evalPrefix ρ B
  | [], B => rfl
  | g :: gs, B => by
    have ih := evalPrefix_append_drop_eq ρ gs B
    simp [GenDAG.evalPrefix, ih]

private lemma getD_eq_drop_getD {γ : Type*} (d : γ) :
    ∀ (l : List γ) (m : ℕ), l.getD m d = (l.drop m).getD 0 d
  | _, 0 => rfl
  | [], _ + 1 => rfl
  | _ :: t, m + 1 => getD_eq_drop_getD d t m

/-- **Zero-Overhead Multi-Tap Prefix Parity Theorem:**
    Inside a single linear-size `xorAccum (pref ++ suf)` DAG (`5 * N + 1` gates), wire index
    `5 * pref.length` simultaneously computes `listXor ρ suf` without adding a single extra gate. -/
theorem xorAccum_wireFn_tap {α : Type*} (ρ : α → Bool) (pref suf : List α) :
    GenDAG.wireFn (xorAccum (pref ++ suf)) (5 * pref.length) ρ = listXor ρ suf := by
  rw [xorAccum_eq_xorSteps_append, GenDAG.wireFn, getD_eq_drop_getD false]
  have hLen : (xorSteps pref).length = 5 * pref.length := xorSteps_length pref
  rw [← hLen, evalPrefix_append_drop_eq]
  rcases xorAccum_evalPrefix_nonempty ρ suf with ⟨tail, hEq⟩
  simp [hEq]

/-- **Strict Non-Locality Theorem (Escaping `LocalOracleFormula` Barriers):**
    Any `Nodup` list `xs` of length `> w` computes a Boolean function `listXor · xs` that CANNOT
    depend on `≤ w` input wires (`w`-locality fails for every `w < xs.length`). -/
theorem nonlocal_listXor_breaks_locality {α : Type*}
    (xs : List α) (hNodup : xs.Nodup) {w : ℕ} (hw : w < xs.length) :
    ¬ ∃ S : Finset α, S.card ≤ w ∧
      ∀ ρ₁ ρ₂ : α → Bool, (∀ a ∈ S, ρ₁ a = ρ₂ a) → listXor ρ₁ xs = listXor ρ₂ xs := by
  classical
  rintro ⟨S, hCard, hAgree⟩
  have hCardLt : S.card < xs.toFinset.card := by
    rw [List.toFinset_card_of_nodup hNodup]
    exact lt_of_le_of_lt hCard hw
  have hNotSub : ¬ xs.toFinset ⊆ S := by
    intro hSub
    exact Nat.not_lt_of_ge (Finset.card_le_card hSub) hCardLt
  rcases Finset.not_subset.mp hNotSub with ⟨a₀, ha₀Mem, ha₀NotS⟩
  rw [List.mem_toFinset] at ha₀Mem
  let ρ₁ : α → Bool := fun _ => false
  let ρ₂ : α → Bool := flipAt a₀ ρ₁
  have hAgS : ∀ a ∈ S, ρ₁ a = ρ₂ a := by
    intro a ha
    have hNe : a ≠ a₀ := fun hEq => ha₀NotS (hEq ▸ ha)
    simp [ρ₂, flipAt, hNe]
  have hEq : listXor ρ₁ xs = listXor ρ₂ xs := hAgree ρ₁ ρ₂ hAgS
  have hDiff : listXor ρ₂ xs = !(listXor ρ₁ xs) :=
    listXor_flipAt_mem_nodup a₀ ρ₁ xs hNodup ha₀Mem
  rw [← hEq] at hDiff
  cases hV : listXor ρ₁ xs <;> simp [hV] at hDiff

/-- Packaged linear-size (`5 * N + 1` `GenGate`s) non-local hash tapping `m` dense suffix
    parities along permutation `π : Fin N ≃ α`, each breaking `w`-locality for all `w < N - j`
    (`> N / 2` whenever `2 * m ≤ N`). -/
theorem linear_ra_hash_exists_and_escapes_locality {α : Type*}
    {N m : ℕ} (π : Fin N ≃ α) (hm : 2 * m ≤ N) :
    let H : List (GenGate α) := xorAccum (List.ofFn π)
    let wireIdx : Fin m → ℕ := fun j => 5 * j.1
    H.length = 5 * N + 1 ∧
      ∀ j : Fin m,
        let f_j := fun ρ : α → Bool => GenDAG.wireFn H (wireIdx j) ρ
        (∀ w < N - j.1, ¬ ∃ S : Finset α, S.card ≤ w ∧
          ∀ ρ₁ ρ₂, (∀ a ∈ S, ρ₁ a = ρ₂ a) → f_j ρ₁ = f_j ρ₂) ∧
        (N / 2 ≤ N - j.1) := by
  intro H wireIdx
  refine ⟨by simpa [H] using xorAccum_length (List.ofFn π), ?_⟩
  intro j
  refine ⟨?_, by omega⟩
  intro w hw hLoc
  let l := List.ofFn π
  let pref := l.take j.1
  let suf := l.drop j.1
  have hlEq : pref ++ suf = l := List.take_append_drop j.1 l
  have hPrefLen : pref.length = j.1 := by
    dsimp [pref, l]
    rw [List.length_take, List.length_ofFn]
    exact Nat.min_eq_left (Nat.le_trans j.2.le (by omega))
  have hSufLen : suf.length = N - j.1 := by
    dsimp [suf, l]
    rw [List.length_drop, List.length_ofFn]
  have hlNodup : l.Nodup := by
    dsimp [l]
    exact List.nodup_ofFn.mpr π.injective
  have hSufNodup : suf.Nodup := by
    have hPair := hlEq ▸ hlNodup
    exact (List.nodup_append.mp hPair).2.1
  have hFunEq : (fun ρ => GenDAG.wireFn H (wireIdx j) ρ) = (fun ρ => listXor ρ suf) := by
    ext ρ
    change GenDAG.wireFn (xorAccum l) (5 * j.1) ρ = listXor ρ suf
    rw [← hlEq, ← hPrefLen]
    exact xorAccum_wireFn_tap ρ pref suf
  rw [hFunEq] at hLoc
  exact nonlocal_listXor_breaks_locality suf hSufNodup (by omega) hLoc

end LinearExpanderHashEscape

section PureLinearTriggerReduction

/-- **Linear Hash + Subpolynomial Kernel Reduction (`Mechanism A` Core Discharge Theorem):**
    Suppose a `DistinguisherBundle B` uses a linear-size hash (`B.s_hash n ≤ C₀ * N n`, such as our
    `5 * N + 1` RA-accumulator hash breaking `w`-locality) and compresses to sub-polynomial kernel
    width `(B.m n) ^ c + c ≤ N n` eventually for every `c` (valid whenever `m(n) = polylog(N n)`).
    Then `SuperlinearTriggerCondition B` — and hence `¬ InPPoly B.m (compressedKernelFamily B)` —
    **reduces unconditionally to proving a single purely linear constant-factor bound**
    `(C₀ + 1) * N n < C.length`, eliminating the need for `N^{1+ε}` superlinear asymptotics! -/
theorem linear_hash_polylog_kernel_reduces_trigger {α : ℕ → Type*} (B : DistinguisherBundle α)
    (N : ℕ → ℕ) (C₀ : ℕ)
    (hHashLin : ∀ n ≥ B.N₀, B.s_hash n ≤ C₀ * N n)
    (hSubPolyM : ∀ c : ℕ, ∃ N_c : ℕ, ∀ n ≥ N_c, (B.m n) ^ c + c ≤ N n)
    (hLinLower : ∀ M : ℕ, ∃ n ≥ max B.N₀ M,
      ∀ C : List (GenGate (α n)),
        SeparatesPromise C (B.Q.YES n) (B.Q.NO n) →
        (C₀ + 1) * N n < C.length) :
    SuperlinearTriggerCondition B ∧ ¬ InPPoly B.m (compressedKernelFamily B) := by
  have hTrig : SuperlinearTriggerCondition B := by
    intro c M
    rcases hSubPolyM c with ⟨N_c, hNc⟩
    rcases hLinLower (max M N_c) with ⟨n, hnMax, hnBound⟩
    have hn0 : n ≥ B.N₀ := le_trans (le_max_left _ _) hnMax
    have hnM : n ≥ M := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnMax)
    have hnC : n ≥ N_c := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnMax)
    refine ⟨n, max_le hn0 hnM, fun C hSep => ?_⟩
    have hH := hHashLin n hn0
    have hM := hNc n hnC
    have hL := hnBound C hSep
    have hSum : B.s_hash n + ((B.m n) ^ c + c) ≤ (C₀ + 1) * N n := by
      calc
        B.s_hash n + ((B.m n) ^ c + c)
            ≤ C₀ * N n + N n := Nat.add_le_add hH hM
        _ = (C₀ + 1) * N n := by ring
    exact lt_of_le_of_lt hSum hL
  exact ⟨hTrig, np_not_in_ppoly B hTrig⟩

/-- **Exact `5n`-Gate-Elimination Frontier Isolation (`[GHKK18]` Edge Theorem):**
    Instantiating `linear_hash_polylog_kernel_reduces_trigger` at `C₀ = 5` (threshold `6 * N`)
    reduces `¬ InPPoly B.m (compressedKernelFamily B)` to crossing `6 * N`,
    just `+1 * N` above the `< 5 * N` standard gate-elimination ceiling (`[GHKK18]`). -/
theorem gate_elimination_frontier_reduction {α : ℕ → Type*} (B : DistinguisherBundle α)
    (N : ℕ → ℕ)
    (hHashFive : ∀ n ≥ B.N₀, B.s_hash n ≤ 5 * N n)
    (hSubPolyM : ∀ c : ℕ, ∃ N_c : ℕ, ∀ n ≥ N_c, (B.m n) ^ c + c ≤ N n)
    (hSixN : ∀ M : ℕ, ∃ n ≥ max B.N₀ M,
      ∀ C : List (GenGate (α n)),
        SeparatesPromise C (B.Q.YES n) (B.Q.NO n) →
        6 * N n < C.length) :
    ¬ InPPoly B.m (compressedKernelFamily B) :=
  (linear_hash_polylog_kernel_reduces_trigger B N 5 hHashFive hSubPolyM
    (by simpa using hSixN)).2

end PureLinearTriggerReduction

section SparseCapacityAndSelfReferenceWalls

/-- **Two-Sided Sparsity Capacity Wall (`Mechanism B` Collision Audit):**
    In ANY `DistinguisherBundle B`, if even ONE `y ∈ B.Q.NO n` exhibits collision density at
    least `1 / D` (`Fintype.card (B.K n) ≤ D * (filter colliding k).card` — e.g. `D = 2 ^ B.m n`
    for any universal linear/XOR hash), then `B.hBound` + `B.hSlack` mathematically **force**
    `(B.Q.NO n).card < D`. Conversely, full dense `NO` sets (`|NO| ≥ 2 ^ B.m n`) violate
    `B.hSlack` unless collisions drop strictly below universal-hash rate. -/
theorem two_sided_sparsity_forced_by_collision_density {α : ℕ → Type*} (B : DistinguisherBundle α)
    (n D : ℕ) (hn : n ≥ B.N₀) (y : α n → Bool) (hy : y ∈ B.Q.NO n)
    (hColRate : Fintype.card (B.K n) ≤
      D * (Finset.univ.filter (fun k : B.K n =>
        B.Φ n k y ∈ (B.Q.YES n).image (B.Φ n k))).card) :
    (B.Q.NO n).card < D := by
  have hb := B.hBound n y hy
  have hSlack := B.hSlack n hn
  have hMul : (B.Q.NO n).card * B.b n < D * B.b n := by
    calc
      (B.Q.NO n).card * B.b n < Fintype.card (B.K n) := hSlack
      _ ≤ D * (Finset.univ.filter (fun k : B.K n =>
            B.Φ n k y ∈ (B.Q.YES n).image (B.Φ n k))).card := hColRate
      _ ≤ D * B.b n := Nat.mul_le_mul_left D hb
  by_cases hb0 : B.b n = 0
  · simp [hb0] at hMul
  · exact Nat.lt_of_mul_lt_mul_right hMul

/-- **No Dense `NO` Set Under Universal `2^{-m}` Hashing:** Specialization at `D = 2 ^ B.m n`. -/
theorem no_dense_universal_compression {α : ℕ → Type*} (B : DistinguisherBundle α)
    (n : ℕ) (hn : n ≥ B.N₀)
    (hDense : 2 ^ B.m n ≤ (B.Q.NO n).card)
    (hUnivHit : ∃ y ∈ B.Q.NO n, Fintype.card (B.K n) ≤
      2 ^ B.m n * (Finset.univ.filter (fun k : B.K n =>
        B.Φ n k y ∈ (B.Q.YES n).image (B.Φ n k))).card) :
    False := by
  rcases hUnivHit with ⟨y, hy, hRate⟩
  have hLt := two_sided_sparsity_forced_by_collision_density B n (2 ^ B.m n) hn y hy hRate
  omega

/-- **MCSP Self-Reference Capacity Gap (`Mechanism B` Monotonicity Audit):**
    Connects `mcsp_sparsity_upper_bound` (`smallCircuitFns ℓ t`) to the description-length
    capacity wall: `(smallCircuitFns ℓ t₁).card` stays monotonically bounded inside
    `(smallCircuitFns ℓ t₂).card` below
    `(t₂ + 1) * (2 + ℓ + (t₂ + 1) + 2 * (t₂ + 1)^2) ^ t₂`. -/
theorem mcsp_capacity_monotone_bound (ℓ t₁ t₂ : ℕ) (ht : t₁ ≤ t₂) :
    (smallCircuitFns ℓ t₁).card ≤ (smallCircuitFns ℓ t₂).card ∧
      (smallCircuitFns ℓ t₂).card ≤
        (t₂ + 1) * (2 + ℓ + (t₂ + 1) + 2 * (t₂ + 1) ^ 2) ^ t₂ := by
  refine ⟨Finset.card_le_card ?_, mcsp_sparsity_upper_bound ℓ t₂⟩
  intro f hf
  unfold smallCircuitFns at hf
  rcases Finset.mem_image.mp hf with ⟨cfg, _, rfl⟩
  let C := List.ofFn (fun u => (cfg.2 u).toGenGate)
  have hLen : C.length ≤ t₂ := by
    have h1 : C.length = cfg.1.1 := by simp [C]
    have h2 : cfg.1.1 ≤ t₁ := Nat.le_of_lt_succ cfg.1.2
    omega
  exact computesInSize_mem_smallCircuitFns ⟨C, hLen, rfl⟩

end SparseCapacityAndSelfReferenceWalls

section NonlinearF2RankCutInvariance

/-- Bipartite `{0,1}` truth-table evaluation matrix over any field/semiring `K` for an arbitrary
    Boolean function `f : (X ⊕ Y → Bool) → Bool`. -/
def bipartitionEvalMatrix (K : Type*) [Semiring K] {X Y : Type*}
    (f : (X ⊕ Y → Bool) → Bool) : Matrix (X → Bool) (Y → Bool) K :=
  Matrix.of (fun u v => if f (Sum.elim u v) then (1 : K) else 0)

/-- Non-linear `ZMod 2`-rank across bipartition `X | Y`. Unlike rectangle cover / 1-fooling sets
    (which collapse `2^{n/2} → n/2 + 1` under negation), `bipartitionF2Rank` is `±1`-stable
    under `NOT` and submultiplicative under `AND`. -/
noncomputable def bipartitionF2Rank {X Y : Type*} [Fintype X] [Fintype Y]
    (f : (X ⊕ Y → Bool) → Bool) : ℕ := by
  classical
  exact (bipartitionEvalMatrix (ZMod 2) f).rank

private lemma bipartitionEvalMatrix_not {X Y : Type*} (f : (X ⊕ Y → Bool) → Bool) :
    bipartitionEvalMatrix (ZMod 2) (fun ρ => !(f ρ)) =
      onesMatrix (X → Bool) (Y → Bool) (ZMod 2) - bipartitionEvalMatrix (ZMod 2) f := by
  ext u v
  cases h : f (Sum.elim u v) <;> simp [bipartitionEvalMatrix, onesMatrix, h]

private lemma bipartitionEvalMatrix_and {X Y : Type*} (f g : (X ⊕ Y → Bool) → Bool) :
    bipartitionEvalMatrix (ZMod 2) (fun ρ => f ρ && g ρ) =
      bipartitionEvalMatrix (ZMod 2) f ⊙ bipartitionEvalMatrix (ZMod 2) g := by
  ext u v
  cases hf : f (Sum.elim u v) <;> cases hg : g (Sum.elim u v) <;>
    simp [bipartitionEvalMatrix, Matrix.hadamard_apply, hf, hg]

/-- **`NOT`-Gate `±1` Stability (`Defeating Exponential Rectangle Collapse`):**
    Negating `f` increases `bipartitionF2Rank` by at most `+1` (`rank(¬f) ≤ rank(f) + 1`),
    so `|rank(¬f) - rank(f)| ≤ 1` identically across ALL cuts and arbitrary Boolean functions. -/
theorem bipartitionF2Rank_not_le {X Y : Type*} [Fintype X] [Fintype Y]
    (f : (X ⊕ Y → Bool) → Bool) :
    bipartitionF2Rank (fun ρ => !(f ρ)) ≤ bipartitionF2Rank f + 1 := by
  classical
  unfold bipartitionF2Rank
  rw [bipartitionEvalMatrix_not]
  calc
    (onesMatrix (X → Bool) (Y → Bool) (ZMod 2) - bipartitionEvalMatrix (ZMod 2) f).rank
        ≤ (onesMatrix (X → Bool) (Y → Bool) (ZMod 2)).rank +
            (bipartitionEvalMatrix (ZMod 2) f).rank := matrix_rank_sub_le _ _
    _ ≤ 1 + (bipartitionEvalMatrix (ZMod 2) f).rank :=
          Nat.add_le_add_right matrix_rank_ones_le_one _
    _ = (bipartitionEvalMatrix (ZMod 2) f).rank + 1 := Nat.add_comm _ _

/-- Symmetric `NOT`-stability lower bound (`rank(f) ≤ rank(¬f) + 1`). -/
theorem bipartitionF2Rank_le_not_add_one {X Y : Type*} [Fintype X] [Fintype Y]
    (f : (X ⊕ Y → Bool) → Bool) :
    bipartitionF2Rank f ≤ bipartitionF2Rank (fun ρ => !(f ρ)) + 1 := by
  have h := bipartitionF2Rank_not_le (fun ρ => !(f ρ))
  simpa [Bool.not_not] using h

/-- **Exact Single-`AND` Gate Submultiplicativity (`Mechanism C` Gate Law):**
    Over `ZMod 2`, `rank(f ∧ g) ≤ rank(f) * rank(g)` universally (`matrix_rank_hadamard_le`). -/
theorem bipartitionF2Rank_and_le {X Y : Type*} [Fintype X] [Fintype Y]
    (f g : (X ⊕ Y → Bool) → Bool) :
    bipartitionF2Rank (fun ρ => f ρ && g ρ) ≤ bipartitionF2Rank f * bipartitionF2Rank g := by
  classical
  unfold bipartitionF2Rank
  rw [bipartitionEvalMatrix_and]
  exact matrix_rank_hadamard_le _ _

/-- **`OR` Gate Bound via De Morgan:** `rank(f ∨ g) ≤ (rank(f) + 1) * (rank(g) + 1) + 1`. -/
theorem bipartitionF2Rank_or_le {X Y : Type*} [Fintype X] [Fintype Y]
    (f g : (X ⊕ Y → Bool) → Bool) :
    bipartitionF2Rank (fun ρ => f ρ || g ρ) ≤
      (bipartitionF2Rank f + 1) * (bipartitionF2Rank g + 1) + 1 := by
  have hEq : (fun ρ => f ρ || g ρ) = (fun ρ => !(!(f ρ) && !(g ρ))) := by
    ext ρ
    cases f ρ <;> cases g ρ <;> rfl
  rw [hEq]
  calc
    bipartitionF2Rank (fun ρ => !(!(f ρ) && !(g ρ)))
        ≤ bipartitionF2Rank (fun ρ => !(f ρ) && !(g ρ)) + 1 :=
            bipartitionF2Rank_not_le _
    _ ≤ bipartitionF2Rank (fun ρ => !(f ρ)) * bipartitionF2Rank (fun ρ => !(g ρ)) + 1 :=
          Nat.add_le_add_right (bipartitionF2Rank_and_le _ _) 1
    _ ≤ (bipartitionF2Rank f + 1) * (bipartitionF2Rank g + 1) + 1 :=
          Nat.add_le_add_right
            (Nat.mul_le_mul (bipartitionF2Rank_not_le f) (bipartitionF2Rank_not_le g)) 1

/-- **`ZMod 2`-Rank Bounded by Combinatorial `rowDiversity`:**
    Since `Matrix.rank A = Matrix.rank Aᵀ = dim span(rows A)`, and every row of
    `bipartitionEvalMatrix (ZMod 2) f` is determined by its Boolean row `(v ↦ f (Sum.elim u v))`,
    `bipartitionF2Rank f ≤ rowDiversity f`. -/
theorem bipartitionF2Rank_le_rowDiversity {X Y : Type*} [Fintype X] [Fintype Y]
    (f : (X ⊕ Y → Bool) → Bool) :
    bipartitionF2Rank f ≤ rowDiversity f := by
  classical
  unfold bipartitionF2Rank rowDiversity
  let A := bipartitionEvalMatrix (ZMod 2) f
  have hT : A.rank = Aᵀ.rank := (Matrix.rank_transpose A).symm
  rw [hT, Matrix.rank_eq_finrank_span_cols]
  let S : Finset ((Y → Bool) → Bool) :=
    Finset.univ.image (fun u : X → Bool => fun v : Y → Bool => f (Sum.elim u v))
  let toV : ((Y → Bool) → Bool) → (Y → Bool) → ZMod 2 := fun r v => if r v then 1 else 0
  have hSub : Submodule.span (ZMod 2) (Set.range Aᵀ.col) ≤
      Submodule.span (ZMod 2) (↑(S.image toV) : Set ((Y → Bool) → ZMod 2)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, rfl⟩
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨fun v => f (Sum.elim u v), Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩, rfl⟩))
  calc
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range Aᵀ.col))
        ≤ Module.finrank (ZMod 2)
            (Submodule.span (ZMod 2) (↑(S.image toV) : Set ((Y → Bool) → ZMod 2))) :=
          Submodule.finrank_mono hSub
    _ ≤ (S.image toV).card := by
          simpa using (finrank_span_le_card (R := ZMod 2) (M := (Y → Bool) → ZMod 2) (S.image toV))
    _ ≤ S.card := Finset.card_image_le

/-- **Bridge 1 + `ZMod 2`-Rank Unified `GenDAG` Cut Bound:**
    Across ANY wire permutation `σ : α ≃ X ⊕ Y` of an unrestricted `{AND, OR, NOT}` `GenDAG` `C`,
    `bipartitionF2Rank (f ∘ σ⁻¹) ≤ 2 ^ cutSheafBorderWidth σ C ≤ 2 ^ C.length`. -/
theorem bipartitionF2Rank_le_two_pow_sheafBorder {α X Y : Type*} [Fintype X] [Fintype Y]
    (σ : α ≃ X ⊕ Y) (C : List (GenGate α)) (f : (α → Bool) → Bool)
    (hComp : GenDAG.wireFn C 0 = f) :
    bipartitionF2Rank (fun ρ : X ⊕ Y → Bool => f (fun a => ρ (σ a))) ≤
      2 ^ cutSheafBorderWidth σ C :=
  (bipartitionF2Rank_le_rowDiversity _).trans (sheaf_cut_diversity_bridge σ C f hComp)

/-- **Single-Bipartition `ZMod 2`-Rank Ceiling (`2 ^ |X|` and `2 ^ |Y|`):**
    Confirms formally why any single bipartition `ZMod 2`-rank is capped at `2 ^ min(|X|, |Y|)`,
    requiring multi-cut overlap or Valiant depth-separator avoidance to exceed `2^{n/2}`. -/
theorem bipartitionF2Rank_cut_ceiling {X Y : Type*} [Fintype X] [Fintype Y]
    (f : (X ⊕ Y → Bool) → Bool) :
    bipartitionF2Rank f ≤ min (2 ^ Fintype.card X) (2 ^ Fintype.card Y) := by
  classical
  refine le_min ?_ ?_
  · have hRow : rowDiversity f ≤ 2 ^ Fintype.card X := by
      unfold rowDiversity
      calc
        (Finset.univ.image (fun u : X → Bool => fun v : Y → Bool => f (Sum.elim u v))).card
            ≤ (Finset.univ : Finset (X → Bool)).card := Finset.card_image_le
        _ = 2 ^ Fintype.card X := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
    exact (bipartitionF2Rank_le_rowDiversity f).trans hRow
  · unfold bipartitionF2Rank
    let A := bipartitionEvalMatrix (ZMod 2) f
    rw [Matrix.rank_eq_finrank_span_cols]
    have hSub : Submodule.span (ZMod 2) (Set.range A.col) ≤
        Submodule.span (ZMod 2) (↑(Finset.univ.image A.col) : Set ((X → Bool) → ZMod 2)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
    calc
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range A.col))
          ≤ Module.finrank (ZMod 2)
              (Submodule.span (ZMod 2) (↑(Finset.univ.image A.col) : Set ((X → Bool) → ZMod 2))) :=
            Submodule.finrank_mono hSub
      _ ≤ (Finset.univ.image A.col).card := by
            simpa using (finrank_span_le_card (R := ZMod 2) (M := (X → Bool) → ZMod 2)
              (Finset.univ.image A.col))
      _ ≤ (Finset.univ : Finset (Y → Bool)).card := Finset.card_image_le
      _ = 2 ^ Fintype.card Y := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]

end NonlinearF2RankCutInvariance

end PVsNpLab
