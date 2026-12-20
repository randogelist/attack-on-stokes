import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.Spine.Fourth
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandZeta
import AHVRPrimeBoundary
import AHVRPrimeGerm
import AHVRPrimeMoments

/-!
Native endpoint inventory for the conductor-one fourth-power criterion.
Keep the historical AHVR declarations separate from the proof below.
The type of a declaration alone cannot tell us its axiom dependencies.
-/

namespace Secondgen.Admission.OddURH.PrincipalFourth

open SplitPNT GrandReadout OverflowResidueRH

#check AHVR.PrimeReconstruction.RawCharacterEstimate (1 : DirichletCharacter ℂ 1)
#print AHVR.PrimeReconstruction.RawCharacterEstimate
#check AHVR.PrimeReconstruction.boundaryPrimeEstimate_of_characterPNT
#print axioms AHVR.PrimeReconstruction.boundaryPrimeEstimate_of_characterPNT
#check AHVR.principal_zeroCountingMeasure_from_continuedPrimePowers
#print axioms AHVR.principal_zeroCountingMeasure_from_continuedPrimePowers
#check AHVR.principal_zeroCountingMeasure_from_primePowerMoments
#print axioms AHVR.principal_zeroCountingMeasure_from_primePowerMoments

#print SplitPNT.FourthAt
#check SplitPNT.fourth_mean ℚ
#check SplitPNT.level_nonzero ℚ
#print axioms SplitPNT.fourth_mean
#print axioms SplitPNT.level_nonzero

-- The direct path keeps the ordinary primes and the literal entire xi.
#check SplitPNT.prefix_eq_riesz
#check SplitPNT.interpolate
#print axioms SplitPNT.interpolate
#print SplitPNT.MeanLower
#check GrandReadout.Xi.object
#check GrandReadout.Xi.coeff_power
#print axioms GrandReadout.Xi.object
#check SplitPNT.polar_nonzero
#print axioms SplitPNT.polar_nonzero
#check entireRiemannXi_one_sub
#check riemannHypothesis_iff_entireRiemannXi_zeros_on_critical_line
#print axioms riemannHypothesis_iff_entireRiemannXi_zeros_on_critical_line

end Secondgen.Admission.OddURH.PrincipalFourth
