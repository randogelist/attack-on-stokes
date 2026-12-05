import LanglandsAssembly.ATierCayley

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace ATierCayley

example : GolPhiCayleyZeroLoss ↔ _root_.RiemannHypothesis :=
  golPhiZeroLoss_iff_nativeRH

example : ZetaCayleyZeroLoss ↔ _root_.RiemannHypothesis :=
  zetaZeroLoss_iff_nativeRH

example : GolPhiCayleySaturation ↔ _root_.RiemannHypothesis :=
  saturation_iff_nativeRH

example : GolPhiCayleyUnitEnergyPreservation ↔ _root_.RiemannHypothesis :=
  unitEnergyPreservation_iff_nativeRH

/- Keep the exact external theorem dependency visible in native output. -/
#print axioms LanglandsAssembly.ATierCayley.CAYLEY_RH_A_TIER_CLOSURE_ATLAS
#print axioms LanglandsAssembly.ATierCayley.zetaZeroLoss_iff_nativeRH
#print axioms LanglandsAssembly.ATierCayley.saturation_iff_nativeRH

end ATierCayley
end LanglandsAssembly
