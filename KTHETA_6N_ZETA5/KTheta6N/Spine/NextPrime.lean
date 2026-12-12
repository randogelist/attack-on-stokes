import KTheta6N.Spine.CHAIN_ZETA_5_IRRAT_CUSTOM
import KTheta6N.Spine.KThetaStage3Small

/-!
# PNT bridge for the frozen small-prime rate

This is an uncompiled candidate. `KThetaStage3Small` supplies a source
proof of the exact small-prime mass bound using the vendored PNT development;
`SmallPrimeBridge` was part of the user's FIX5 standard-only axiom audit.
This file connects these declarations and removes precisely that hypothesis
from the conditional root. It does not prove the other eight hypotheses.
The vendored PNT and the new declarations require an external Lean 4.33.0
build and theorem-level standard-axiom audit before any promotion.
-/

namespace KTheta.CustomChain.NextPrime

noncomputable section

/-- Candidate discharge of the exact small-prime mass hypothesis. -/
theorem primeMassUpper : Stage2.SmallCore.PrimeMassUpper :=
  Stage3.Small.primeMassUpper

/-- Candidate unconditional small-band lower rate for the exact frozen L. -/
theorem smallBandRate :
    RateLower CustomPrimeSum.small (-(1/3 : ℝ)) :=
  CustomSmallPrimeBridge.smallRate_of_primeMass primeMassUpper

/-- The previously audited conditional root with its prime-mass hypothesis
supplied by the candidate PNT proof. All eight other inputs remain explicit.
In particular, this theorem is conditional and is not unconditional closure. -/
theorem irrational_actual_of_eight_inputs
    (hsmall : CustomSmall.FrozenSmallCoefficientBound)
    (hmiddle : MiddleCoefficients)
    (hhigh : HighCoefficients)
    (htail : TailCoefficients)
    (M I : ℝ)
    (hcap : Arch.FrozenPotentialCap M I)
    (hconfig : Arch.FrozenConfigurationBound M I)
    (hmiddleRate : RateLower CustomPrimeSum.middle (-(86421/50000 : ℝ)))
    (hhighRate : RateLower CustomPrimeSum.high (-(145/4 : ℝ))) :
    Irrational (riemannZeta (5 : ℂ)).re :=
  irrational_actual_of_custom_inputs hsmall hmiddle hhigh htail M I hcap hconfig
    primeMassUpper hmiddleRate hhighRate

end
end KTheta.CustomChain.NextPrime
