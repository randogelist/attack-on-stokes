import RoyalCourtWOB.Spine.LevelColor
import RoyalCourtWOB.Spine.Splitting

/-!
Derive dense sets of decisions from the scheduled requests. Here
genericity only refers to dense sets carrying a ground code.
-/
namespace RoyalCourtWOB

set_option autoImplicit false

universe u v w

variable {κ : Type u} [LinearOrder κ] {Q : Type v} {N : Type w}
    {old : Family} {r : BaseRel} {A : Agenda κ Q N} {P : DigitOrder Q N}

def decisionSet (P : DigitOrder Q N) (T : κ → Set ℕ) (a : N) : Set Q :=
  {q | ∃ i b, P.fixedOn q a (T i) b}

/-- Only two consequences of the generic interpretation are used below,
meeting coded dense sets and correctness of a forced digit. -/
structure DigitInterpretation (P : DigitOrder Q N) where
  value : N → Set ℕ
  present : Function.Surjective value
  generic : Set Q
  coded : Set Q → Prop
  meets : ∀ D, coded D → P.DenseDigits D → ∃ q, q ∈ generic ∧ q ∈ D
  sound : ∀ q ∈ generic, ∀ a n b, P.bit q a n b → (n ∈ value a ↔ b = true)

theorem Agenda.dense_decisionSet (A : Agenda κ Q N) (P : DigitOrder Q N)
    (old : Family) (r : BaseRel) (ho : OrdersBase old r)
    (closed : A.PrefixClosure P old r) (thin : P.Thinning old) (a : N) :
    P.DenseDigits (decisionSet P (A.levels P old r) a) := by
  intro p
  obtain ⟨i, hi⟩ := A.covers a p
  have hs := (A.levels_eligible P old r ho closed thin i).2.2.2
  rw [hi] at hs
  obtain ⟨q, b, hq, hb⟩ := hs
  exact ⟨q, hq, i, b, hb⟩

/-- This conclusion is stronger than almost containment. Each real
contains or misses an entire tower level. -/
theorem DigitInterpretation.decide (G : DigitInterpretation P)
    {T : κ → Set ℕ} (hm : ∀ a, G.coded (decisionSet P T a))
    (hd : ∀ a, P.DenseDigits (decisionSet P T a)) (t : Set ℕ) :
    ∃ i, T i ⊆ t ∨ T i ⊆ tᶜ := by
  obtain ⟨a, ha⟩ := G.present t
  subst t
  obtain ⟨q, hq, hmem⟩ := G.meets _ (hm a) (hd a)
  change ∃ i b, P.fixedOn q a (T i) b at hmem
  obtain ⟨i, b, hb⟩ := hmem
  refine ⟨i, ?_⟩
  cases b with
  | false =>
    right
    intro n hn ht
    have he := (G.sound q hq a n false (hb n hn)).mp ht
    cases he
  | true =>
    left
    intro n hn
    exact (G.sound q hq a n true (hb n hn)).mpr rfl

/-- A scheduled tower in the outer universe. The old diagonal closure,
the ground order and the coding of the decision sets still need an
interpretation in the actual extension. -/
structure Scheduled (A : Agenda κ Q N) (P : DigitOrder Q N)
    (old : Family) (r : BaseRel) (G : DigitInterpretation P) : Prop where
  order : OrdersBase old r
  diagonals : A.PrefixClosure P old r
  thin : P.Thinning old
  coded : ∀ a, G.coded (decisionSet P (A.levels P old r) a)

namespace Scheduled

variable {G : DigitInterpretation P} (d : Scheduled A P old r G)

include d in
theorem contains_or_misses (t : Set ℕ) :
    ∃ i, A.levels P old r i ⊆ t ∨ A.levels P old r i ⊆ tᶜ :=
  G.decide d.coded (A.dense_decisionSet P old r d.order d.diagonals d.thin) t

include d in
theorem no_split : ¬ ∃ t, SplitsTower (A.levels P old r) t := by
  rintro ⟨t, hs⟩
  obtain ⟨i, hi⟩ := d.contains_or_misses t
  rcases hi with h | h
  · obtain ⟨n, _, hn, ht⟩ := (hs i 0).2
    exact ht (h hn)
  · obtain ⟨n, _, hn, ht⟩ := (hs i 0).1
    exact h hn ht

include d in
theorem trace (alg : TraceAlgebra old) : TraceTower old (A.levels P old r) := by
  have h := A.levels_eligible P old r d.order d.diagonals d.thin
  obtain ⟨i, _⟩ := d.contains_or_misses Set.univ
  refine
    { toTraceAlgebra := alg
      nonempty := ⟨i⟩
      stage := fun j => (h j).1
      infinite := fun j => (h j).2.1
      descending := ?_
      decides := ?_ }
  · intro j k hjk
    rcases lt_or_eq_of_le hjk with hlt | he
    · exact (h k).2.2.1 j hlt
    · subst k
      exact AlmostSubset.refl _
  · intro t _
    obtain ⟨j, hj⟩ := d.contains_or_misses t
    exact ⟨j, hj.imp AlmostSubset.of_subset AlmostSubset.of_subset⟩

end Scheduled
end RoyalCourtWOB
