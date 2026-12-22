import URHConditional.Spine.S01.SignStarts.Spine.Target
import URHConditional.Spine.S01.SignStarts.Spine.Rational
import URHConditional.Spine.S01.SignStarts.Spine.Reduction

/-! Preserve all eight sectors. The tests below only remove directions
for which the original rational block can be shown nonnegative. -/
set_option autoImplicit false
namespace URHConditional.S01Core.Full
open SignStarts
variable {F : TheEndOfRH.RHFamilyData}

def UncertifiedDirections (P : Providers F) : Prop :=
  ∀ x : (family F).Object, ∀ m : ℕ, 2 ≤ m →
    (profile P x).bound ≤ m → ∀ w : Fin m → ℤ, (∃ i j, w i * w j < 0) →
      ¬ Certified (profile P x) (2*m) w →
      0 ≤ block (profile P x).toCode (2*m) (fun i => (w i : ℚ))

theorem partATarget_iff_uncertified (P : Providers F)
    (size : ∀ x, (profile P x).Bounded) :
    PartATarget P ↔ UncertifiedDirections P := by
  refine (mixed_sign_iff P size).trans ?_
  constructor
  · exact fun h x m hm hd w hw _ => h x m hm hd w hw
  · intro h x m hm hd w hw
    by_cases hc : Certified (profile P x) (2*m) w
    · exact block_of_certified (by omega) (by omega) hc
    · exact h x m hm hd w hw hc

/-- Where a row has the required bias, a failing direction must exceed
the rational fifth-moment threshold. Other rows retain every mixed test. -/
def FifthRemainder (P : Providers F) : Prop :=
  ∀ x : (family F).Object, ∀ m : ℕ, 2 ≤ m →
    (profile P x).bound ≤ m → ∀ w : Fin m → ℤ, (∃ i j, w i * w j < 0) →
      (Sized (profile P x) → 2401 * momentQ w 0 < momentQ w 5) →
      0 ≤ block (profile P x).toCode (2*m) (fun i => (w i : ℚ))

theorem partATarget_iff_fifth (P : Providers F)
    (size : ∀ x, (profile P x).Bounded) :
    PartATarget P ↔ FifthRemainder P := by
  constructor
  · intro h x m hm hd w hw _
    exact (mixed_sign_iff P size).mp h x m hm hd w hw
  · intro h
    apply (partATarget_iff_uncertified P size).mpr
    intro x m hm hd w hw hn
    refine h x m hm hd w hw ?_
    intro hs
    exact lt_of_not_ge (fun ht => hn (certified_of_test (w := w) (size x) hs ht))

theorem arithmetic_iff_fifth (A : ArithmeticInputs F) :
    PartATarget A.data ↔ FifthRemainder A.data :=
  partATarget_iff_fifth A.data A.sizes

def AboveRuns (P : Providers F) (cut : (family F).Object → ℕ) : Prop :=
  ∀ x : (family F).Object, ∀ m : ℕ, 2 ≤ m →
    (profile P x).bound ≤ m → ∀ w : Fin m → ℤ, (∃ i j, w i * w j < 0) →
      cut x < (starts w).card →
      0 ≤ block (profile P x).toCode (2*m) (fun i => (w i : ℚ))

theorem partATarget_iff_above_runs (P : Providers F)
    (size : ∀ x, (profile P x).Bounded) (law : MomentLaw)
    (cut : (family F).Object → ℕ)
    (funded : ∀ x m, 2 ≤ m → (profile P x).bound ≤ m →
      SignStarts.Uniform (profile P x) (2*m) (cut x)) :
    PartATarget P ↔ AboveRuns P cut := by
  constructor
  · intro h x m hm hd w hw _
    exact (mixed_sign_iff P size).mp h x m hm hd w hw
  · intro h
    apply (partATarget_iff_uncertified P size).mpr
    intro x m hm hd w hw hn
    exact h x m hm hd w hw (lt_of_not_ge fun hs =>
      hn (certified_of_runs (law m w) hs (funded x m hm hd)))

end URHConditional.S01Core.Full
