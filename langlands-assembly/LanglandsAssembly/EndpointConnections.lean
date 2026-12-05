import LanglandsAssembly.ATierCayley
import LanglandsAssembly.ATierHXY
import LanglandsAssembly.LanglandsCompletion
import LanglandsAssembly.NativeEndpoints

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory
open scoped Topology CompactlySupported

namespace LanglandsAssembly

/--
The explicit top-down bridge from a selected family's `GRAND_RH_PLUS` endpoint
to literal Mathlib RH.  This is a conditional Langlands specialization, not an
A-Tier theorem.
-/
structure GrandRHPlusRiemannSpecialization (F : LanglandsFamily) where
  nativeRH_of_grandRHPlus :
    GRAND_RH_PLUS F → _root_.RiemannHypothesis

/--
Compatibility of the distinguished principal Langlands datum with the existing
AHVR and AHVRPNT endpoint objects.
-/
structure PrincipalEndpointCompatibility
    (native : NativeEndpointBatch) (F : LanglandsFamily) where
  datum : F.Datum
  primeStatistic_eq :
    ∀ X : ℕ, ∀ f : TestFunction,
      F.primeStatistic datum X f =
        native.principalAHVRPNT.primeStatistic X f
  zeroStatistic_eq :
    ∀ f : TestFunction,
      F.zeroStatistic datum f =
        native.principalAHVRPNT.zeroStatistic f
  zeroStatistic_eq_ahvrIntegral :
    ∀ f : TestFunction,
      native.principalAHVRPNT.zeroStatistic f =
        MeasureTheory.integral (fun t : ℝ => f t)
          native.principalAHVR.zeroMeasure

/-- Inputs for the conditional top-down endpoint connection. -/
structure ConnectedEndpointInput (F : LanglandsFamily) where
  native : NativeEndpointBatch
  grandRHPlus : GRAND_RH_PLUS F
  specialization : GrandRHPlusRiemannSpecialization F
  principal : PrincipalEndpointCompatibility native F

/--
All currently connected endpoint consequences.  The Riemann-side criteria are
derived from the selected `GRAND_RH_PLUS` hypothesis through the explicit
specialization.  AHVR and AHVRPNT are connected to one distinguished datum by
the explicit principal compatibility.
-/
structure ConnectedEndpointConsequences
    (native : NativeEndpointBatch) (F : LanglandsFamily) where
  grandRHPlus : GRAND_RH_PLUS F
  nativeRH : _root_.RiemannHypothesis
  hxy : ∀ X Y : ℕ, ATierHXY.HXY X Y
  h00 : ATierHXY.H00
  h00_iff_hvrVariationOne :
    ATierHXY.H00 ↔
      ∀ N : ℕ, native.hvrBernstein.actualVariation N = 1
  allSlopeQQRH : AllSlopeQQRH
  cofinalSlopeQQRH : CofinalSlopeQQRH
  allSlopePositivity :
    AllSlopePositivity native.qqrh.angularProfile
  cayleyGolPhiZeroLoss : ATierCayley.GolPhiCayleyZeroLoss
  cayleyZetaZeroLoss : ATierCayley.ZetaCayleyZeroLoss
  cayleySaturation : ATierCayley.GolPhiCayleySaturation
  cayleyUnitEnergyPreservation :
    ATierCayley.GolPhiCayleyUnitEnergyPreservation
  hvrBernstein : HVRBernsteinGrowth
  hvrResolvent : HVRPositiveResolvent
  principalAHVR : PrincipalAHVR
  principalAHVRPNT : PrincipalAHVRPNT
  principalDatum : F.Datum
  principalReconstruction :
    ∀ f : TestFunction,
      Tendsto (fun X : ℕ => F.primeStatistic principalDatum X f)
        atTop (𝓝 (F.zeroStatistic principalDatum f))
  principalZeroStatistic_eq_ahvrIntegral :
    ∀ f : TestFunction,
      F.zeroStatistic principalDatum f =
        MeasureTheory.integral (fun t : ℝ => f t)
          native.principalAHVR.zeroMeasure

/-- Connect all registered endpoints under the explicit conditional bridges. -/
def connectEndpoints {F : LanglandsFamily}
    (input : ConnectedEndpointInput F) :
    ConnectedEndpointConsequences input.native F := by
  have hRH : _root_.RiemannHypothesis :=
    input.specialization.nativeRH_of_grandRHPlus input.grandRHPlus
  have hH00 : ATierHXY.H00 :=
    ATierHXY.H00_iff_nativeRH.mpr hRH
  refine
    { grandRHPlus := input.grandRHPlus
      nativeRH := hRH
      hxy := fun X Y => (ATierHXY.HXY_iff_nativeRH X Y).mpr hRH
      h00 := hH00
      h00_iff_hvrVariationOne := ?_
      allSlopeQQRH := input.native.qqrh.rh_iff_allSlope.mp hRH
      cofinalSlopeQQRH := input.native.qqrh.rh_iff_cofinalSlope.mp hRH
      allSlopePositivity :=
        input.native.qqrh.rh_iff_allSlopePositivity.mp hRH
      cayleyGolPhiZeroLoss :=
        ATierCayley.golPhiZeroLoss_iff_nativeRH.mpr hRH
      cayleyZetaZeroLoss :=
        ATierCayley.zetaZeroLoss_iff_nativeRH.mpr hRH
      cayleySaturation :=
        ATierCayley.saturation_iff_nativeRH.mpr hRH
      cayleyUnitEnergyPreservation :=
        ATierCayley.unitEnergyPreservation_iff_nativeRH.mpr hRH
      hvrBernstein := input.native.hvrBernstein
      hvrResolvent := input.native.hvrResolvent
      principalAHVR := input.native.principalAHVR
      principalAHVRPNT := input.native.principalAHVRPNT
      principalDatum := input.principal.datum
      principalReconstruction := ?_
      principalZeroStatistic_eq_ahvrIntegral := ?_ }
  · constructor
    · intro _ N
      exact input.native.hvrBernstein.variation_one N
    · intro _
      exact hH00
  · intro f
    simpa only [input.principal.primeStatistic_eq,
      input.principal.zeroStatistic_eq] using
        input.native.principalAHVRPNT.reconstruction f
  · intro f
    calc
      F.zeroStatistic input.principal.datum f =
          input.native.principalAHVRPNT.zeroStatistic f :=
        input.principal.zeroStatistic_eq f
      _ = MeasureTheory.integral (fun t : ℝ => f t)
          input.native.principalAHVR.zeroMeasure :=
        input.principal.zeroStatistic_eq_ahvrIntegral f

end LanglandsAssembly
