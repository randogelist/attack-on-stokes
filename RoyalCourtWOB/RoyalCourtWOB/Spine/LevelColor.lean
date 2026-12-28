import RoyalCourtWOB.Spine.Requests

/-!
A conditional level-color argument in the style of Fischer and
Schembecker, Lemma 4.39. The monochromatic subcondition must itself
force the selected digits. No product-to-iteration transfer is implicit.
-/
namespace RoyalCourtWOB

set_option autoImplicit false

universe v w

variable {Q : Type v} {N : Type w}

/-- A front at index j decides membership of sample j. Its nodes may
encode many coordinates. The maps of nodes onto digit values are supplied
by a reading of the name on the fronts.

The thinning law quantifies over admissible colorings. In particular
there is no requirement about arbitrary colorings added in the extension. -/
structure LevelReading (P : DigitOrder Q N) (old : Family) (a : N) (p : Q)
    (d : Set ℕ) where
  Node : ℕ → Type
  sample : ℕ → ℕ
  growing : ∀ j, j ≤ sample j
  inside : ∀ j, sample j ∈ d
  live : Q → ∀ j, Node j → Prop
  color : ∀ j, Node j → Bool
  coded : ((j : ℕ) → Node j → Bool) → Prop
  isCode : coded color
  refineColor : ∀ c, coded c →
    ∃ (q : Q) (b : Bool) (J : Set ℕ), P.stronger q p ∧ old J ∧ J.Infinite ∧
      ∀ j ∈ J, ∀ z, live q j z → c j z = b
  imageOld : ∀ J : Set ℕ, old J → old (sample '' J)
  reads : ∀ q, P.stronger q p → ∀ (j : ℕ) (b : Bool),
    (∀ z, live q j z → color j z = b) → P.bit q a (sample j) b

/-- Only refinements with the reading property should be live as target
conditions. A relation with a smaller domain of refinements may use the
following formulation, which keeps the initial fusion condition explicit. -/
structure FusedReading (P : DigitOrder Q N) (old : Family) (a : N) (p : Q)
    (d : Set ℕ) where
  q₀ : Q
  below : P.stronger q₀ p
  trans : ∀ q, P.stronger q q₀ → P.stronger q₀ p → P.stronger q p
  front : LevelReading P old a q₀ d

namespace DigitOrder

variable {P : DigitOrder Q N} {old : Family}

def HasFronts (P : DigitOrder Q N) (old : Family) : Prop :=
  ∀ a p d, old d → d.Infinite → Nonempty (FusedReading P old a p d)

theorem thinning_of_fronts (h : P.HasFronts old) : P.Thinning old := by
  intro a p d hd hinf
  obtain ⟨R⟩ := h a p d hd hinf
  let L := R.front
  obtain ⟨q, b, J, hq, hj, hjinf, mono⟩ := L.refineColor L.color L.isCode
  have large : (L.sample '' J).Infinite := by
    intro hf
    obtain ⟨k, hk⟩ := hf.bddAbove
    apply hjinf
    apply (Set.finite_Iic k).subset
    intro j hmem
    exact le_trans (L.growing j) (hk (show L.sample j ∈ L.sample '' J from ⟨j,hmem,rfl⟩))
  refine ⟨L.sample '' J, L.imageOld J hj, large, ?_, q, b, R.trans q hq R.below, ?_⟩
  · rintro _ ⟨j, _, rfl⟩
    exact L.inside j
  · rintro _ ⟨j, hj', rfl⟩
    exact L.reads q hq j b (mono j hj')

end DigitOrder
end RoyalCourtWOB
