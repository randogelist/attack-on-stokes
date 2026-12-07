import AttackOnCollatz.AHVRSupportPairCover
import AttackOnCollatz.SharpVarianceFrontier

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Principal sharp-AHVRPNT Collatz capstones

This module attaches the literature-aligned Mazur and prime-pair exceptional-
mass spine to the literal principal sharp-cutoff AHVRPNT input. The remaining
classical `RHToContinuousDyadicVariance` provider stays explicit; no new
analytic theorem is asserted here.
-/

/-- Principal sharp AHVRPNT plus the continuous variance block, the two
published Mazur density conclusions, and the explicit pair exceptional mass
imply ordinary Collatz. -/
theorem AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_EXCEPTIONAL_MASS_CLOSURE
    (hSharp : SharpPrincipal.PrincipalSharp)
    (hBlocks : RHToContinuousDyadicVariance)
    (hMazur : MazurPublishedOrdinaryDensity)
    (hExceptional : CollatzMovingPairExceptionalMassZero) :
    PublishedOrdinaryCollatz :=
  AHVRPNT_MAZUR_PUBLISHED_COLLATZ_EXCEPTIONAL_MASS_CLOSURE
    hMazur
    (AHVRPNT_FIXED_WINDOW_VARIANCE_of_blocks hSharp hBlocks)
    hExceptional

/-- Direct pair-defect H2 form of the principal sharp capstone. -/
theorem AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_PAIR_DEFECT_H2_CLOSURE
    (hSharp : SharpPrincipal.PrincipalSharp)
    (hBlocks : RHToContinuousDyadicVariance)
    (hMazur : MazurPublishedOrdinaryDensity)
    (hH2 : CollatzMaskedMovingPairDefectH2) :
    PublishedOrdinaryCollatz :=
  AHVRPNT_MAZUR_PUBLISHED_COLLATZ_PAIR_DEFECT_H2_CLOSURE
    hMazur
    (AHVRPNT_FIXED_WINDOW_VARIANCE_of_blocks hSharp hBlocks)
    hH2

/-- Exact ordinary-Collatz/pair-defect equivalence under principal sharp
AHVRPNT, the classical variance block, and the two published Mazur density
conclusions. -/
theorem AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_IFF_PAIR_DEFECT_ZERO
    (hSharp : SharpPrincipal.PrincipalSharp)
    (hBlocks : RHToContinuousDyadicVariance)
    (hMazur : MazurPublishedOrdinaryDensity) :
    PublishedOrdinaryCollatz ↔ PrimeMinimumPairDefectZero :=
  AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PAIR_DEFECT_ZERO
    hMazur
    (AHVRPNT_FIXED_WINDOW_VARIANCE_of_blocks hSharp hBlocks)

end AttackOnCollatz
