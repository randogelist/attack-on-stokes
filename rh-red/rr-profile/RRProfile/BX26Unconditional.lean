import RHRedPrimeRoot.Spine.Radial
import RRProfile.BX26.Spine.Contour

/-!
BX26. Candidate for rh-red/rr-profile/RRProfile/BX26Unconditional.lean.
Source interfaces at 26657530c4a3f4633106848772b03de8a909448c.
Prepared for native checking. The direct application avoids the packing pass,
the higher-conductor implication and the converse from the LCM inequality.
-/

set_option autoImplicit false

namespace RRProfile.BX26.Unconditional

open RHRedPrimeRoot.RRProfile.BX26

/-- Expose the exact conductor-one input to the contour theorem. -/
theorem principal : _root_.RiemannHypothesis :=
  RHInterchange.fromFixedBound RHRedPrimeRoot.fixedBound

theorem envelope : Envelope :=
  RRProfile.BX26.envelope_of_rh principal

/-- No hypothesis on zeros or on the LCM sequence is supplied by the caller. -/
theorem four : IntegerTest 4 :=
  RRProfile.BX26.four_of_rh principal

theorem main :
    ∀ j : ℕ, 2 ≤ j → V (2 * j ^ 2) < 4 ^ (j ^ 3) * V (j ^ 2) ^ 4 :=
  four

theorem classification (b : ℕ) : IntegerTest b ↔ 4 ≤ b :=
  bases_of_envelope envelope b

#print axioms RHNative.CompactPrimeError.star_inequality
#print axioms RHRedPrimeRoot.data_of_uniform
#print axioms RHRedPrimeRoot.radial_eventual
#print axioms RHRedPrimeRoot.fixedBound
#print axioms RHInterchange.fromFixedBound
#print axioms RRProfile.BX26.four_of_rh
#print axioms principal
#print axioms envelope
#print axioms four
#print axioms main
#print axioms classification

end RRProfile.BX26.Unconditional
