import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import PVsNpLab.AsymmetricSymmetrization
import PVsNpLab.UnrestrictedCutInformation

/-!
# Hardness Magnification Bridge & The Locality Barrier (Angle 2)

Literature Borrowed & Cited:
1. Albert Atserias & Moritz Müller (`arXiv:2503.24061v2`, 2025), *Simple general magnification of
   circuit lower bounds* (`Def 7`, `Theorem 8` `(n,m,n^{-ε},1/8)` distinguishers of weight `≤ ⌈2n^ε⌉`,
   `Theorem 9` & `Theorem 12` sparse `NP` / `NTIME` magnification thresholds).
2. Lijie Chen, Shuichi Hirahara, Igor C. Oliveira, Ján Pich, Ninad Rajgopal & Rahul Santhanam
   (`arXiv:1911.08297v1`, ITCS 2020 / J. ACM 2022), *Beyond Natural Proofs: Hardness Magnification
   and Locality* (`Sec 1.3`, `Sec 5`: evading Razborov–Rudich via sparsity vs the Locality Barrier).

Machine-Verified Results (zero `sorry`):
1. **Zero-Overhead Multi-Output `GenDAG` Composition (`composeGenDAG`):**
   `composeGenDAG_length` (`(composeGenDAG C_out wireIdx H).length = C_out.length + H.length`) and
   `composeGenDAG_evalPrefix` — embeds any outer `{AND, OR, NOT}` DAG `C_out : List (GenGate (Fin m))`
   onto `m` wires of an inner hash DAG `H : List (GenGate α)` via `.and w w` identity wiring
   with ZERO gate overhead.
2. **Sparse Distinguisher Counting & Existence (`single_distinguisher_exists`,
   `amplified_hash_tuple_exists`, `amplified_hash_tuple_of_sparse`):**
   Pure finite counting over sparse `Q` (`Q.card ≤ q`): if each NO instance `y ∈ R_no` has
   at most `c` colliding hashes per `x ∈ Q` out of `M` hashes, taking `r` hashes with
   `R_no.card * (Q.card * c)^r < M^r` guarantees an explicit universal `r`-tuple separating ALL
   `Q` from ALL `R_no`.
3. **Hardness Magnification Amplification (`hardness_magnification_conditional`):**
   If sparse promise `(Q, R_no)` defeats `{AND, OR, NOT}` DAGs of size `< s_hash + s_fp` while
   distinguisher `Φ k₀` is computable in size `≤ s_hash`, then the compressed fingerprint promise
   `(Q.image (Φ k₀), R_no.image (Φ k₀))` defeats all DAGs of size `< s_fp`.
4. **Formal Locality Barrier Audit (`LocalOracleFormula`, `local_oracle_compression_barrier`):**
   Proves that whenever each hash coordinate reads `≤ w` inputs (like Atserias–Müller `w ≤ ⌈2n^ε⌉`),
   separating `(Q, R_no)` collapses into a `w`-local oracle formula of size `s_fp`.
-/

namespace PVsNpLab

section MultiOutputDAGComposition

private def translateGate {α : Type*} {m : ℕ} (offset hLen : ℕ) (wireIdx : Fin m → ℕ) :
    GenGate (Fin m) → GenGate α
  | .const b => .const b
  | .var j => .and (offset + wireIdx j) (offset + wireIdx j)
  | .not i => .not (if i < offset then i else offset + hLen)
  | .and i j => .and (if i < offset then i else offset + hLen)
      (if j < offset then j else offset + hLen)
  | .or i j => .or (if i < offset then i else offset + hLen)
      (if j < offset then j else offset + hLen)

private def translateOut {α : Type*} {m : ℕ} (hLen : ℕ) (wireIdx : Fin m → ℕ) :
    List (GenGate (Fin m)) → List (GenGate α)
  | [] => []
  | g :: gs => translateGate gs.length hLen wireIdx g :: translateOut hLen wireIdx gs

/-- Zero-overhead `{AND, OR, NOT}` DAG composition feeding `m` wires of `H` (`wireIdx`)
    into outer DAG `C_out`. Total size equals `C_out.length + H.length` exactly. -/
def composeGenDAG {α : Type*} {m : ℕ} (C_out : List (GenGate (Fin m)))
    (wireIdx : Fin m → ℕ) (H : List (GenGate α)) : List (GenGate α) :=
  translateOut H.length wireIdx C_out ++ H

@[simp]
private theorem translateOut_length {α : Type*} {m : ℕ} (hLen : ℕ) (wireIdx : Fin m → ℕ)
    (C_out : List (GenGate (Fin m))) :
    (translateOut (α := α) hLen wireIdx C_out).length = C_out.length := by
  induction C_out with
  | nil => rfl
  | cons g gs ih => simp [translateOut, ih]

@[simp]
theorem composeGenDAG_length {α : Type*} {m : ℕ} (C_out : List (GenGate (Fin m)))
    (wireIdx : Fin m → ℕ) (H : List (GenGate α)) :
    (composeGenDAG C_out wireIdx H).length = C_out.length + H.length := by
  simp [composeGenDAG]

private lemma translate_evalPrefix_drop {α : Type*} {m : ℕ} (hLen : ℕ) (wireIdx : Fin m → ℕ)
    (C_out : List (GenGate (Fin m))) (H : List (GenGate α)) (ρ : α → Bool) :
    (GenDAG.evalPrefix ρ (translateOut hLen wireIdx C_out ++ H)).drop C_out.length =
      GenDAG.evalPrefix ρ H := by
  induction C_out with
  | nil => rfl
  | cons g gs ih =>
    simp [translateOut, GenDAG.evalPrefix, ih]

private lemma take_getD_eq_of_lt {γ : Type*} (d : γ) :
    ∀ (l : List γ) (n i : ℕ), i < n → (l.take n).getD i d = l.getD i d
  | [], _, _, _ => by simp
  | _ :: _, 0, _, hi => by omega
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: t, n + 1, i + 1, hi => take_getD_eq_of_lt d t n i (by omega)

private lemma drop_getD_eq {γ : Type*} (d : γ) :
    ∀ (l : List γ) (m k : ℕ), l.getD (m + k) d = (l.drop m).getD k d
  | l, 0, k => by simp
  | [], _ + 1, _ => by simp
  | _ :: t, m + 1, k => by simpa [Nat.succ_add] using drop_getD_eq d t m k

theorem composeGenDAG_evalPrefix {α : Type*} {m : ℕ} (C_out : List (GenGate (Fin m)))
    (wireIdx : Fin m → ℕ) (H : List (GenGate α)) (ρ : α → Bool) :
    (GenDAG.evalPrefix ρ (composeGenDAG C_out wireIdx H)).take C_out.length =
      GenDAG.evalPrefix (fun j => GenDAG.wireFn H (wireIdx j) ρ) C_out := by
  unfold composeGenDAG
  induction C_out with
  | nil => rfl
  | cons g gs ih =>
    have hTake :
        (GenDAG.evalPrefix ρ (translateOut H.length wireIdx gs ++ H)).take gs.length =
          GenDAG.evalPrefix (fun j => GenDAG.wireFn H (wireIdx j) ρ) gs := ih
    have hDrop :
        (GenDAG.evalPrefix ρ (translateOut H.length wireIdx gs ++ H)).drop gs.length =
          GenDAG.evalPrefix ρ H :=
      translate_evalPrefix_drop H.length wireIdx gs H ρ
    have hIdx : ∀ i : ℕ,
        (GenDAG.evalPrefix ρ (translateOut H.length wireIdx gs ++ H)).getD
          (if i < gs.length then i else gs.length + H.length) false =
        (GenDAG.evalPrefix (fun j => GenDAG.wireFn H (wireIdx j) ρ) gs).getD i false := by
      intro i
      by_cases hi : i < gs.length
      · rw [if_pos hi, ← take_getD_eq_of_lt false _ gs.length i hi, hTake]
      · rw [if_neg hi]
        rw [list_getD_of_length_le _ false _ (by simp)]
        exact (list_getD_of_length_le _ false _ (by simp; omega)).symm
    have hVar : ∀ j : Fin m,
        (GenDAG.evalPrefix ρ (translateOut H.length wireIdx gs ++ H)).getD
          (gs.length + wireIdx j) false =
        GenDAG.wireFn H (wireIdx j) ρ := by
      intro j
      rw [drop_getD_eq false _ gs.length (wireIdx j), hDrop]
      rfl
    cases g with
    | const b =>
      simp only [translateOut, List.cons_append, translateGate, GenDAG.evalPrefix,
        List.length_cons, List.take_succ_cons, hTake]
    | var j =>
      simp only [translateOut, List.cons_append, translateGate, GenDAG.evalPrefix,
        List.length_cons, List.take_succ_cons, hTake, hVar j, Bool.and_self]
    | not i =>
      simp only [translateOut, List.cons_append, translateGate, GenDAG.evalPrefix,
        List.length_cons, List.take_succ_cons, hTake, hIdx i]
    | and i j =>
      simp only [translateOut, List.cons_append, translateGate, GenDAG.evalPrefix,
        List.length_cons, List.take_succ_cons, hTake, hIdx i, hIdx j]
    | or i j =>
      simp only [translateOut, List.cons_append, translateGate, GenDAG.evalPrefix,
        List.length_cons, List.take_succ_cons, hTake, hIdx i, hIdx j]

theorem composeGenDAG_wireFn_zero {α : Type*} {m : ℕ} (C_out : List (GenGate (Fin m)))
    (wireIdx : Fin m → ℕ) (H : List (GenGate α)) (hNonEmpty : C_out ≠ []) (ρ : α → Bool) :
    GenDAG.wireFn (composeGenDAG C_out wireIdx H) 0 ρ =
      GenDAG.wireFn C_out 0 (fun j => GenDAG.wireFn H (wireIdx j) ρ) := by
  have hTake := composeGenDAG_evalPrefix C_out wireIdx H ρ
  have hLenPos : 0 < C_out.length := List.length_pos_of_ne_nil hNonEmpty
  have h0 :
      (GenDAG.evalPrefix ρ (composeGenDAG C_out wireIdx H)).getD 0 false =
        ((GenDAG.evalPrefix ρ (composeGenDAG C_out wireIdx H)).take C_out.length).getD 0 false :=
    (take_getD_eq_of_lt false _ C_out.length 0 hLenPos).symm
  rw [GenDAG.wireFn, h0, hTake]
  rfl

end MultiOutputDAGComposition

section SparseDistinguishers

/-- **Single Distinguisher Existence Lemma (Atserias–Müller Compression Core):**
    If every NO instance `y ∈ R_no` collides with `Φ k (Q)` for at most `b` hashes `k : K`,
    and `R_no.card * b < Fintype.card K`, there exists a SINGLE fixed `k₀ : K` separating
    ALL of `Q` from ALL of `R_no`. -/
theorem single_distinguisher_exists {X K Z : Type*} [DecidableEq Z] [Fintype K]
    (Q R_no : Finset X) (Φ : K → X → Z) (b : ℕ)
    (hBound : ∀ y ∈ R_no, (Finset.univ.filter (fun k : K => Φ k y ∈ Q.image (Φ k))).card ≤ b)
    (hSlack : R_no.card * b < Fintype.card K) :
    ∃ k₀ : K, ∀ x ∈ Q, ∀ y ∈ R_no, Φ k₀ x ≠ Φ k₀ y := by
  classical
  let badFor : X → Finset K := fun y => Finset.univ.filter (fun k : K => Φ k y ∈ Q.image (Φ k))
  let badAll : Finset K := R_no.biUnion badFor
  have hBadCard : badAll.card ≤ R_no.card * b := by
    calc
      badAll.card ≤ ∑ y ∈ R_no, (badFor y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ R_no, b := Finset.sum_le_sum (fun y hy => hBound y hy)
      _ = R_no.card * b := by simp [Finset.sum_const, smul_eq_mul]
  have hLt : badAll.card < (Finset.univ : Finset K).card := by
    simpa [Finset.card_univ] using Nat.lt_of_le_of_lt hBadCard hSlack
  have hDiffNonempty : (Finset.univ \ badAll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hEmpty
    have hSub : (Finset.univ : Finset K) ⊆ badAll := Finset.sdiff_eq_empty_iff_subset.mp hEmpty
    have hGe := Finset.card_le_card hSub
    omega
  rcases hDiffNonempty with ⟨k₀, hk₀⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hk₀
  refine ⟨k₀, fun x hx y hy hEq => ?_⟩
  apply hk₀
  refine Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  exact Finset.mem_image.mpr ⟨x, hx, hEq⟩

/-- **Hash-Tuple Distinguisher Amplification:**
    Amplifies a single hash family `H : Fin M → X → Z` (where each `y ∈ R_no` collides with `Q`
    on at most `b₁` indices) into an `r`-tuple `idx : Fin r → Fin M` separating ALL `Q` from `R_no`
    whenever `R_no.card * b₁ ^ r < M ^ r`. -/
theorem amplified_hash_tuple_exists {X Z : Type*} [DecidableEq Z]
    (M r : ℕ) (Q R_no : Finset X) (H : Fin M → X → Z) (b₁ : ℕ)
    (hBound : ∀ y ∈ R_no, (Finset.univ.filter (fun i : Fin M => H i y ∈ Q.image (H i))).card ≤ b₁)
    (hSlack : R_no.card * b₁ ^ r < M ^ r) :
    ∃ idx : Fin r → Fin M, ∀ x ∈ Q, ∀ y ∈ R_no,
      (fun j => H (idx j) x) ≠ (fun j => H (idx j) y) := by
  classical
  let Φ : (Fin r → Fin M) → X → (Fin r → Z) := fun tuple x j => H (tuple j) x
  have hBoundTuple : ∀ y ∈ R_no,
      (Finset.univ.filter (fun tuple : Fin r → Fin M => Φ tuple y ∈ Q.image (Φ tuple))).card ≤
        b₁ ^ r := by
    intro y hy
    let badOne : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => H i y ∈ Q.image (H i))
    let embed : (Fin r → ↥badOne) → (Fin r → Fin M) := fun t j => (t j).1
    have hSub : Finset.univ.filter (fun tuple : Fin r → Fin M => Φ tuple y ∈ Q.image (Φ tuple)) ⊆
        (Finset.univ : Finset (Fin r → ↥badOne)).image embed := by
      intro tuple ht
      rw [Finset.mem_filter] at ht
      rcases Finset.mem_image.mp ht.2 with ⟨x, hx, hEq⟩
      refine Finset.mem_image.mpr ⟨(fun j => ⟨tuple j, ?_⟩), Finset.mem_univ _, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨x, hx, ?_⟩⟩
      exact congrFun hEq j
    calc
      (Finset.univ.filter (fun tuple : Fin r → Fin M => Φ tuple y ∈ Q.image (Φ tuple))).card
          ≤ ((Finset.univ : Finset (Fin r → ↥badOne)).image embed).card :=
            Finset.card_le_card hSub
      _ ≤ (Finset.univ : Finset (Fin r → ↥badOne)).card := Finset.card_image_le
      _ = badOne.card ^ r := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      _ ≤ b₁ ^ r := Nat.pow_le_pow_left (hBound y hy) r
  have hCardK : Fintype.card (Fin r → Fin M) = M ^ r := by
    simp [Fintype.card_fun, Fintype.card_fin]
  rw [← hCardK] at hSlack
  exact single_distinguisher_exists Q R_no Φ (b₁ ^ r) hBoundTuple hSlack

/-- **Sparsity-Driven Amplifier Corollary (`|Q| ≤ q`):**
    If pairwise collisions between any `(x, y) ∈ Q × R_no` occur on at most `c` of `M` hashes,
    and `Q.card ≤ q`, then `b₁ ≤ q * c`, so `R_no.card * (q * c) ^ r < M ^ r` suffices. -/
theorem amplified_hash_tuple_of_sparse {X Z : Type*} [DecidableEq Z]
    (M r q c : ℕ) (Q R_no : Finset X) (hSparse : Q.card ≤ q)
    (H : Fin M → X → Z)
    (hPair : ∀ x ∈ Q, ∀ y ∈ R_no, (Finset.univ.filter (fun i : Fin M => H i x = H i y)).card ≤ c)
    (hSlack : R_no.card * (q * c) ^ r < M ^ r) :
    ∃ idx : Fin r → Fin M, ∀ x ∈ Q, ∀ y ∈ R_no,
      (fun j => H (idx j) x) ≠ (fun j => H (idx j) y) := by
  classical
  have hBound : ∀ y ∈ R_no,
      (Finset.univ.filter (fun i : Fin M => H i y ∈ Q.image (H i))).card ≤ q * c := by
    intro y hy
    have hSub : Finset.univ.filter (fun i : Fin M => H i y ∈ Q.image (H i)) ⊆
        Q.biUnion (fun x => Finset.univ.filter (fun i : Fin M => H i x = H i y)) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rcases Finset.mem_image.mp hi.2 with ⟨x, hx, hEq⟩
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩⟩
    calc
      (Finset.univ.filter (fun i : Fin M => H i y ∈ Q.image (H i))).card
          ≤ (Q.biUnion (fun x => Finset.univ.filter (fun i : Fin M => H i x = H i y))).card :=
            Finset.card_le_card hSub
      _ ≤ ∑ x ∈ Q, (Finset.univ.filter (fun i : Fin M => H i x = H i y)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ Q, c := Finset.sum_le_sum (fun x hx => hPair x hx y hy)
      _ = Q.card * c := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ q * c := Nat.mul_le_mul_right c hSparse
  exact amplified_hash_tuple_exists M r Q R_no H (q * c) hBound hSlack

end SparseDistinguishers

section MagnificationAndLocalityBarrier

/-- Promise-separation predicate for a general `{AND, OR, NOT}` DAG `C` on `(Q, R_no)`. -/
def SeparatesPromise {α : Type*} (C : List (GenGate α)) (Q R_no : Finset (α → Bool)) : Prop :=
  (∀ ρ ∈ Q, GenDAG.wireFn C 0 ρ = true) ∧ (∀ ρ ∈ R_no, GenDAG.wireFn C 0 ρ = false)

/-- **Conditional Hardness Magnification Bridge Theorem (Angle 2 Main Result):**
    Let `(Q, R_no)` be a sparse YES/NO promise over `α → Bool` separated by a distinguisher family
    `Φ : K → (α → Bool) → (Fin m → Bool)` where every `Φ k` is implemented by a `GenDAG` of
    size `≤ s_hash`. If NO `{AND, OR, NOT}` DAG of size `< s_hash + s_fp` separates `(Q, R_no)`,
    then there exists a compressed `m`-bit fingerprint problem `(Q.image (Φ k₀), R_no.image (Φ k₀))`
    that CANNOT be decided by any nonempty `{AND, OR, NOT}` DAG of size `< s_fp`! -/
theorem hardness_magnification_conditional {α K : Type*} [Fintype K]
    (m s_hash s_fp b : ℕ) (Q R_no : Finset (α → Bool))
    (H_dag : K → List (GenGate α))
    (wireIdx : K → Fin m → ℕ)
    (hHashSize : ∀ k : K, (H_dag k).length ≤ s_hash)
    (Φ : K → (α → Bool) → (Fin m → Bool))
    (hImpl : ∀ k ρ j, GenDAG.wireFn (H_dag k) (wireIdx k j) ρ = Φ k ρ j)
    (hBound : ∀ y ∈ R_no, (Finset.univ.filter (fun k : K => Φ k y ∈ Q.image (Φ k))).card ≤ b)
    (hSlack : R_no.card * b < Fintype.card K)
    (hHard : ∀ C : List (GenGate α), SeparatesPromise C Q R_no → s_hash + s_fp ≤ C.length) :
    ∃ k₀ : K,
      (∀ x ∈ Q, ∀ y ∈ R_no, Φ k₀ x ≠ Φ k₀ y) ∧
      (∀ C_out : List (GenGate (Fin m)), C_out ≠ [] →
        SeparatesPromise C_out (Q.image (Φ k₀)) (R_no.image (Φ k₀)) →
        s_fp ≤ C_out.length) := by
  classical
  rcases single_distinguisher_exists Q R_no Φ b hBound hSlack with ⟨k₀, hSepK⟩
  refine ⟨k₀, hSepK, fun C_out hNE hSepOut => ?_⟩
  let C_tot := composeGenDAG C_out (wireIdx k₀) (H_dag k₀)
  have hSepTot : SeparatesPromise C_tot Q R_no := by
    refine ⟨fun ρ hρ => ?_, fun ρ hρ => ?_⟩
    · rw [composeGenDAG_wireFn_zero C_out (wireIdx k₀) (H_dag k₀) hNE ρ]
      have hFunEq : (fun j => GenDAG.wireFn (H_dag k₀) (wireIdx k₀ j) ρ) = Φ k₀ ρ := by
        ext j; exact hImpl k₀ ρ j
      rw [hFunEq]
      exact hSepOut.1 (Φ k₀ ρ) (Finset.mem_image.mpr ⟨ρ, hρ, rfl⟩)
    · rw [composeGenDAG_wireFn_zero C_out (wireIdx k₀) (H_dag k₀) hNE ρ]
      have hFunEq : (fun j => GenDAG.wireFn (H_dag k₀) (wireIdx k₀ j) ρ) = Φ k₀ ρ := by
        ext j; exact hImpl k₀ ρ j
      rw [hFunEq]
      exact hSepOut.2 (Φ k₀ ρ) (Finset.mem_image.mpr ⟨ρ, hρ, rfl⟩)
  have hLower := hHard C_tot hSepTot
  have hLen : C_tot.length = C_out.length + (H_dag k₀).length :=
    composeGenDAG_length C_out (wireIdx k₀) (H_dag k₀)
  have hH := hHashSize k₀
  omega

/-- General `{AND, OR, NOT}` formula augmented with arbitrary `w`-local oracle leaves
    (modeling Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam `arXiv:1911.08297v1`). -/
inductive LocalOracleFormula (α : Type*) (w : ℕ) where
  | const (b : Bool) : LocalOracleFormula α w
  | localOracle (fn : (α → Bool) → Bool)
      (hLocal : ∃ S : Finset α, S.card ≤ w ∧
        ∀ ρ₁ ρ₂ : α → Bool, (∀ a ∈ S, ρ₁ a = ρ₂ a) → fn ρ₁ = fn ρ₂) :
      LocalOracleFormula α w
  | not (f : LocalOracleFormula α w) : LocalOracleFormula α w
  | and (f g : LocalOracleFormula α w) : LocalOracleFormula α w
  | or (f g : LocalOracleFormula α w) : LocalOracleFormula α w

def LocalOracleFormula.eval {α : Type*} {w : ℕ} (ρ : α → Bool) :
    LocalOracleFormula α w → Bool
  | .const b => b
  | .localOracle fn _ => fn ρ
  | .not f => !(f.eval ρ)
  | .and f g => f.eval ρ && g.eval ρ
  | .or f g => f.eval ρ || g.eval ρ

def LocalOracleFormula.gateSize {α : Type*} {w : ℕ} : LocalOracleFormula α w → ℕ
  | .const _ => 0
  | .localOracle _ _ => 0
  | .not f => f.gateSize + 1
  | .and f g => f.gateSize + g.gateSize + 1
  | .or f g => f.gateSize + g.gateSize + 1

def liftFormulaWithLocalHash {α : Type*} {m w : ℕ} (h : Fin m → (α → Bool) → Bool)
    (hLocal : ∀ j : Fin m, ∃ S : Finset α, S.card ≤ w ∧
      ∀ ρ₁ ρ₂ : α → Bool, (∀ a ∈ S, ρ₁ a = ρ₂ a) → h j ρ₁ = h j ρ₂) :
    GenFormula (Fin m) → LocalOracleFormula α w
  | .const b => .const b
  | .var j => .localOracle (h j) (hLocal j)
  | .not f => .not (liftFormulaWithLocalHash h hLocal f)
  | .and f g => .and (liftFormulaWithLocalHash h hLocal f) (liftFormulaWithLocalHash h hLocal g)
  | .or f g => .or (liftFormulaWithLocalHash h hLocal f) (liftFormulaWithLocalHash h hLocal g)

@[simp]
theorem liftFormulaWithLocalHash_gateSize {α : Type*} {m w : ℕ}
    (h : Fin m → (α → Bool) → Bool)
    (hLocal : ∀ j : Fin m, ∃ S : Finset α, S.card ≤ w ∧
      ∀ ρ₁ ρ₂ : α → Bool, (∀ a ∈ S, ρ₁ a = ρ₂ a) → h j ρ₁ = h j ρ₂)
    (F : GenFormula (Fin m)) :
    (liftFormulaWithLocalHash h hLocal F).gateSize = F.gateSize := by
  induction F with
  | const _ => rfl
  | var _ => rfl
  | not f ih => simp [liftFormulaWithLocalHash, LocalOracleFormula.gateSize, GenFormula.gateSize, ih]
  | and f g ihf ihg =>
    simp [liftFormulaWithLocalHash, LocalOracleFormula.gateSize, GenFormula.gateSize, ihf, ihg]
  | or f g ihf ihg =>
    simp [liftFormulaWithLocalHash, LocalOracleFormula.gateSize, GenFormula.gateSize, ihf, ihg]

private lemma liftFormulaWithLocalHash_eval {α : Type*} {m w : ℕ}
    (h : Fin m → (α → Bool) → Bool)
    (hLocal : ∀ j : Fin m, ∃ S : Finset α, S.card ≤ w ∧
      ∀ ρ₁ ρ₂ : α → Bool, (∀ a ∈ S, ρ₁ a = ρ₂ a) → h j ρ₁ = h j ρ₂)
    (F : GenFormula (Fin m)) (ρ : α → Bool) :
    (liftFormulaWithLocalHash h hLocal F).eval ρ = F.eval (fun j => h j ρ) := by
  induction F with
  | const _ => rfl
  | var _ => rfl
  | not f ih => simp [liftFormulaWithLocalHash, LocalOracleFormula.eval, GenFormula.eval, ih]
  | and f g ihf ihg =>
    simp [liftFormulaWithLocalHash, LocalOracleFormula.eval, GenFormula.eval, ihf, ihg]
  | or f g ihf ihg =>
    simp [liftFormulaWithLocalHash, LocalOracleFormula.eval, GenFormula.eval, ihf, ihg]

/-- **Locality Barrier Audit Theorem (Chen et al. `arXiv:1911.08297v1` / Atserias–Müller `2503.24061`):**
    If every coordinate `j` of a sparse distinguisher `Φ k₀` reads at most `w` input wires of `α`,
    then any formula `F_out` on `m` bits solving the compressed fingerprint problem induces a
    `w`-local oracle formula on `α` of the EXACT SAME gate size `F_out.gateSize` separating `(Q, R_no)`.
    Hence proof techniques that extend to `w`-local oracle formulas cannot exceed `F_out.gateSize`
    without crossing the locality barrier! -/
theorem local_oracle_compression_barrier {α : Type*} {m w : ℕ}
    (Q R_no : Finset (α → Bool)) (φ : (α → Bool) → (Fin m → Bool))
    (hLocal : ∀ j : Fin m, ∃ S : Finset α, S.card ≤ w ∧
      ∀ ρ₁ ρ₂ : α → Bool, (∀ a ∈ S, ρ₁ a = ρ₂ a) → φ ρ₁ j = φ ρ₂ j)
    (F_out : GenFormula (Fin m))
    (hOut : (∀ z ∈ Q.image φ, F_out.eval z = true) ∧
            (∀ z ∈ R_no.image φ, F_out.eval z = false)) :
    ∃ F_loc : LocalOracleFormula α w,
      F_loc.gateSize = F_out.gateSize ∧
      (∀ ρ ∈ Q, F_loc.eval ρ = true) ∧
      (∀ ρ ∈ R_no, F_loc.eval ρ = false) := by
  let F_loc := liftFormulaWithLocalHash (fun j ρ => φ ρ j) hLocal F_out
  refine ⟨F_loc, liftFormulaWithLocalHash_gateSize _ _ F_out, ?_, ?_⟩
  · intro ρ hρ
    dsimp [F_loc]
    rw [liftFormulaWithLocalHash_eval _ _ F_out ρ]
    exact hOut.1 (φ ρ) (Finset.mem_image.mpr ⟨ρ, hρ, rfl⟩)
  · intro ρ hρ
    dsimp [F_loc]
    rw [liftFormulaWithLocalHash_eval _ _ F_out ρ]
    exact hOut.2 (φ ρ) (Finset.mem_image.mpr ⟨ρ, hρ, rfl⟩)

end MagnificationAndLocalityBarrier

end PVsNpLab
