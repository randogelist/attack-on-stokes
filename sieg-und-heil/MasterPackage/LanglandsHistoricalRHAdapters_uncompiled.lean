import MasterPackage.LanglandsFunctionSpaces_uncompiled
import LanglandsAssembly.ATierHXY
import LanglandsAssembly.ATierCayley

set_option autoImplicit false
noncomputable section

namespace MasterPackage.LanglandsHistoricalRHAdapters

open LanglandsFunctionSpaces

/-! Explicit opt-in legacy adapters only. Their nonstandard dependencies
are retained; the primary unified surface does not import this module. -/

def historicalFunctionSpaceAtlas : FunctionSpaceRHAtlas where
  HXY := LanglandsAssembly.ATierHXY.HXY
  BanachExt := LanglandsAssembly.ATierHXY.BanachExt
  HilbertRep := LanglandsAssembly.ATierHXY.HilbertRep
  HolExt := LanglandsAssembly.ATierHXY.HolExt
  hxy_iff := LanglandsAssembly.ATierHXY.HXY_iff_nativeRH
  banach_iff := LanglandsAssembly.ATierHXY.nativeRH_iff_banachExt
  hilbert_iff := LanglandsAssembly.ATierHXY.nativeRH_iff_hilbertRep
  hol_iff := LanglandsAssembly.ATierHXY.nativeRH_iff_holExt

def historicalPrincipalCayleyAtlas : PrincipalCayleyRHAtlas where
  GolPhiZeroLoss := LanglandsAssembly.ATierCayley.GolPhiCayleyZeroLoss
  ZetaZeroLoss := LanglandsAssembly.ATierCayley.ZetaCayleyZeroLoss
  Saturation := LanglandsAssembly.ATierCayley.GolPhiCayleySaturation
  UnitEnergy := LanglandsAssembly.ATierCayley.GolPhiCayleyUnitEnergyPreservation
  golphi_iff := LanglandsAssembly.ATierCayley.golPhiZeroLoss_iff_nativeRH
  zeta_iff := LanglandsAssembly.ATierCayley.zetaZeroLoss_iff_nativeRH
  saturation_iff := LanglandsAssembly.ATierCayley.saturation_iff_nativeRH
  energy_iff := LanglandsAssembly.ATierCayley.unitEnergyPreservation_iff_nativeRH

end MasterPackage.LanglandsHistoricalRHAdapters

#print axioms MasterPackage.LanglandsHistoricalRHAdapters.historicalFunctionSpaceAtlas
#print axioms MasterPackage.LanglandsHistoricalRHAdapters.historicalPrincipalCayleyAtlas
