import LanglandsAssembly.SoftATierExactPLSIBalancedMomentAmplification

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open PoissonLelongTopLevel
open SoftATierExactPLSIRadialCompleteness
open SoftATierExactPLSIBalancedMomentCompleteness
open SoftATierExactPLSIBalancedMomentAmplification

/-!
# Local balanced-moment amplification audit

The power-one sum-of-squares identity is theorem-level and introduces no custom
axiom.  Consequently the passage from radial completeness to balanced-moment
completeness has no additional research premise.
-/

example (S : SatakeDatum) : 0 ≤ satakeBalancedEnergy S :=
  SATAKE_BALANCED_ENERGY_NONNEG S

example (S : SatakeDatum) :
    satakeBalancedPowerMass S 1 =
      2 * (S.rank : ℝ) + satakeBalancedEnergy S :=
  SATAKE_BALANCED_POWER_MASS_ONE_IDENTITY S

example (S : SatakeDatum) (j : Fin S.rank)
    (h : 0 < satakeRadialDisplacement S j) :
    0 < satakeBalancedEnergy S :=
  SATAKE_BALANCED_ENERGY_POS_OF_RADIAL_DISPLACEMENT S j h

example {V : Type} (S : V → SatakeDatum) :
    RadialToBalancedMomentAmplification S :=
  radialToBalancedMomentAmplification S

example
    (F : LanglandsFamily) {V : Type} (S : V → SatakeDatum) :
    SatakeRadialCompleteness F S →
      SatakeBalancedMomentCompleteness F S :=
  RADIAL_COMPLETENESS_TO_BALANCED_MOMENT_COMPLETENESS F S

#print axioms LanglandsAssembly.SoftATierExactPLSIBalancedMomentAmplification.SATAKE_BALANCED_ENERGY_NONNEG
#print axioms LanglandsAssembly.SoftATierExactPLSIBalancedMomentAmplification.SATAKE_BALANCED_POWER_MASS_ONE_IDENTITY
#print axioms LanglandsAssembly.SoftATierExactPLSIBalancedMomentAmplification.SATAKE_BALANCED_ENERGY_POS_OF_RADIAL_DISPLACEMENT
#print axioms LanglandsAssembly.SoftATierExactPLSIBalancedMomentAmplification.radialToBalancedMomentAmplification
#print axioms LanglandsAssembly.SoftATierExactPLSIBalancedMomentAmplification.RADIAL_COMPLETENESS_TO_BALANCED_MOMENT_COMPLETENESS

end LanglandsAssembly
