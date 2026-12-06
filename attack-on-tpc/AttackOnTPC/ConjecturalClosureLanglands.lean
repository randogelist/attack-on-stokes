import AttackOnTPC.ConjecturalClosureJoint
import AttackOnTPC.UniversalRHShiftedEdge
import LanglandsAssembly.SoftATierExactPLSIMasterClosure
import LanglandsAssembly.UniversalGrandDedekindAxioms

set_option autoImplicit false
noncomputable section

open LanglandsAssembly
open LanglandsAssembly.ATierGrandRHStructural
open LanglandsAssembly.PoissonLelongTopLevel
open LanglandsAssembly.PLSIAxiomatic
open LanglandsAssembly.GrandRHArithmeticSkeleton
open AttackOnTPC.TraceReceiver
open AttackOnTPC.UniversalShiftedEdge

namespace AttackOnTPC.ConjecturalClosure

/-!
Attach the TPC joint certificate to exact existing Langlands project objects.
The native QQRH endpoint concerns literal zeta zeros in the critical strip.
The master PLSI, arithmetic-resolvent, Cayley, and finite-arithmetic nodes all
use the one family selected by the existing exact master bridge package.

The joint certificate numerically penalizes that family's marked zero defect.
For an exact twin readout it is equivalent to TPC together with the selected
project node. The already registered GrandRH endpoint then makes the joint
certificate another TPC-equivalent node. No implication from TPC alone to RH,
and no identification between independently selected families, is asserted.

No new research axiom is declared. All selected endpoint and bridge admissions
remain inherited from the imported project modules.
-/

/-- Literal principal-strip RH and the project's native all-slope zero exclusion. -/
theorem PRINCIPAL_STRIP_RH_IFF_NATIVE_ALL_SLOPE_QQRH :
    PrincipalStripRH ↔ AllSlopeQQRH := by
  constructor
  · intro hRH m hm ρ h0 h1 hWedge hz
    have hline : ρ.re = (1 : ℝ) / 2 := hRH ρ h0 h1 hz
    have hneg : |ρ.im| < 0 := by
      simpa [hline] using hWedge
    exact (not_lt_of_ge (abs_nonneg ρ.im)) hneg
  · intro hAll ρ h0 h1 hz
    by_contra hline
    rcases ATierGrandRHStructural.identities.offLineCapturedBySlope ρ hline with
      ⟨m, hm, hWedge⟩
    exact (hAll m hm ρ h0 h1 hWedge) hz

/-- Cofinal native slopes give the same literal principal-strip statement. -/
theorem PRINCIPAL_STRIP_RH_IFF_NATIVE_COFINAL_SLOPE_QQRH :
    PrincipalStripRH ↔ CofinalSlopeQQRH := by
  constructor
  · intro hRH M hM
    refine ⟨M, le_rfl, ?_⟩
    exact PRINCIPAL_STRIP_RH_IFF_NATIVE_ALL_SLOPE_QQRH.mp hRH M hM
  · intro hCofinal ρ h0 h1 hz
    by_contra hline
    rcases ATierGrandRHStructural.identities.offLineCapturedBySlope ρ hline with
      ⟨M, hM, hWedge⟩
    rcases hCofinal M hM with ⟨m, hm, hQQRH⟩
    have hscale : M * |ρ.re - (1 : ℝ) / 2| ≤
        m * |ρ.re - (1 : ℝ) / 2| :=
      mul_le_mul_of_nonneg_right hm (abs_nonneg _)
    exact (hQQRH ρ h0 h1 (lt_of_lt_of_le hWedge hscale)) hz

/-- Reuse the registered native identification with Mathlib's literal RH predicate. -/
theorem PRINCIPAL_STRIP_RH_IFF_NATIVE_RIEMANN_HYPOTHESIS :
    PrincipalStripRH ↔ _root_.RiemannHypothesis :=
  PRINCIPAL_STRIP_RH_IFF_NATIVE_ALL_SLOPE_QQRH.trans
    ATierableAxiomEndpoints.A_TIERABLE_QQRH_ENDPOINT.rh_iff_allSlope.symm

/-- Reuse the registered identification instead of changing Mathlib's RH definition. -/
theorem NATIVE_RIEMANN_HYPOTHESIS_TO_PRINCIPAL_STRIP
    (hRH : _root_.RiemannHypothesis) : PrincipalStripRH :=
  PRINCIPAL_STRIP_RH_IFF_NATIVE_RIEMANN_HYPOTHESIS.mpr hRH

/-- The existing QQRH endpoint includes its all-slope endpoint, not only an iff. -/
theorem REGISTERED_PRINCIPAL_STRIP_RH : PrincipalStripRH :=
  PRINCIPAL_STRIP_RH_IFF_NATIVE_ALL_SLOPE_QQRH.mpr
    ATierableAxiomEndpoints.A_TIERABLE_QQRH_ENDPOINT.allSlope

/-- The native zeta H_XY package is distinct from the TPC shifted-moment HXY closure. -/
abbrev registeredNativeHXY : ATierableAxiomEndpoints.HXYEndpointPackage :=
  ATierableAxiomEndpoints.A_TIERABLE_HXY_ENDPOINT

theorem PRINCIPAL_STRIP_RH_IFF_NATIVE_HXY (X Y : ℕ) :
    PrincipalStripRH ↔ registeredNativeHXY.hxy X Y :=
  PRINCIPAL_STRIP_RH_IFF_NATIVE_RIEMANN_HYPOTHESIS.trans
    (registeredNativeHXY.equivalences.1 X Y).symm

theorem NATIVE_HXY_IFF_BANACH_EXTENSION (X Y : ℕ) :
    registeredNativeHXY.hxy X Y ↔ registeredNativeHXY.banachExt :=
  (registeredNativeHXY.equivalences.1 X Y).trans
    registeredNativeHXY.equivalences.2.1

theorem NATIVE_BANACH_EXTENSION_IFF_HILBERT_REPRESENTATION :
    registeredNativeHXY.banachExt ↔ registeredNativeHXY.hilbertRep :=
  registeredNativeHXY.equivalences.2.1.symm.trans
    registeredNativeHXY.equivalences.2.2.1

theorem NATIVE_HILBERT_REPRESENTATION_IFF_HOLOMORPHIC_EXTENSION :
    registeredNativeHXY.hilbertRep ↔ registeredNativeHXY.holExt :=
  registeredNativeHXY.equivalences.2.2.1.symm.trans
    registeredNativeHXY.equivalences.2.2.2

/-- The registered native QQRH endpoint supplies the common RH side of this chain. -/
theorem REGISTERED_NATIVE_FUNCTION_SPACE_CLOSURE (X Y : ℕ) :
    registeredNativeHXY.hxy X Y ∧ registeredNativeHXY.banachExt ∧
      registeredNativeHXY.hilbertRep ∧ registeredNativeHXY.holExt := by
  have hRH : _root_.RiemannHypothesis :=
    PRINCIPAL_STRIP_RH_IFF_NATIVE_RIEMANN_HYPOTHESIS.mp REGISTERED_PRINCIPAL_STRIP_RH
  exact ⟨(registeredNativeHXY.equivalences.1 X Y).mpr hRH,
    registeredNativeHXY.equivalences.2.1.mp hRH,
    registeredNativeHXY.equivalences.2.2.1.mp hRH,
    registeredNativeHXY.equivalences.2.2.2.mp hRH⟩

/-- The actual existing exact master package; no replacement object is selected here. -/
abbrev masterBridge : SoftATierExactPLSIMasterClosure.ExactMasterBridgePackage :=
  SoftATierExactPLSIMasterClosure.exactMasterBridgePackage

abbrev masterFamily : LanglandsFamily :=
  SoftATierExactPLSIMasterClosure.langlandsFamily

abbrev masterIdentities : IdentityPackage :=
  SoftATierExactPLSIMasterClosure.cayleyIdentities

abbrev masterPLSIAdapter : GlobalPLSIAdapter masterFamily.nontrivialZero :=
  masterBridge.globalAdapter

abbrev masterReadout : WeightedArithmeticReadout masterBridge.ahvrpntExtension :=
  masterBridge.weightedReadout

abbrev masterArithmeticData : AutomorphicData := masterBridge.arithmeticData

abbrev masterFormalProperties :
    SoftATierExactPLSIMasterClosure.FormalProperties masterBridge :=
  SoftATierExactPLSIMasterClosure.formalProperties

/-- Reconstruction and ordered limits identify the actual resolvent exhaustion node. -/
theorem MASTER_EXHAUSTION_IFF_PLSI :
    AHVRPNTUniversalResolventExhaustion masterReadout ↔
      GlobalConservation masterPLSIAdapter :=
  AHVRPNT_EXHAUSTION_IFF_GLOBAL_PLSI masterReadout

theorem MASTER_PLSI_IFF_GRAND :
    GlobalConservation masterPLSIAdapter ↔ GRAND_RH_PLUS masterFamily :=
  PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH masterFamily masterPLSIAdapter

theorem MASTER_GRAND_IFF_ALL_SLOPE_QQRH :
    GRAND_RH_PLUS masterFamily ↔ FamilyAllSlopeQQRH masterFamily :=
  GRAND_RH_PLUS_iff_familyAllSlopeQQRH masterIdentities masterFamily

theorem MASTER_ALL_SLOPE_IFF_COFINAL_QQRH :
    FamilyAllSlopeQQRH masterFamily ↔ FamilyCofinalSlopeQQRH masterFamily :=
  MASTER_GRAND_IFF_ALL_SLOPE_QQRH.symm.trans
    (GRAND_RH_PLUS_iff_familyCofinalSlopeQQRH masterIdentities masterFamily)

theorem MASTER_COFINAL_QQRH_IFF_CAYLEY_ZERO_LOSS :
    FamilyCofinalSlopeQQRH masterFamily ↔
      FamilyCayleyZeroLoss masterIdentities masterFamily :=
  (GRAND_RH_PLUS_iff_familyCofinalSlopeQQRH masterIdentities masterFamily).symm.trans
    (GRAND_RH_PLUS_iff_familyCayleyZeroLoss masterIdentities masterFamily)

theorem MASTER_CAYLEY_ZERO_LOSS_IFF_SATURATION :
    FamilyCayleyZeroLoss masterIdentities masterFamily ↔
      FamilyCayleySaturation masterIdentities masterFamily :=
  (GRAND_RH_PLUS_iff_familyCayleyZeroLoss masterIdentities masterFamily).symm.trans
    (GRAND_RH_PLUS_iff_familyCayleySaturation masterIdentities masterFamily)

theorem MASTER_CAYLEY_SATURATION_IFF_UNIT_ENERGY :
    FamilyCayleySaturation masterIdentities masterFamily ↔
      FamilyCayleyUnitEnergyPreservation masterIdentities masterFamily :=
  (GRAND_RH_PLUS_iff_familyCayleySaturation masterIdentities masterFamily).symm.trans
    (GRAND_RH_PLUS_iff_familyCayleyUnitEnergyPreservation masterIdentities masterFamily)

/-- The exact zero-preserving alignment connects the same family to its arithmetic data. -/
theorem MASTER_GRAND_IFF_ARITHMETIC_GRAND :
    GRAND_RH_PLUS masterFamily ↔ GRAND_RH masterArithmeticData :=
  GRAND_RH_PLUS_IFF_ARITHMETIC_GRAND_RH
    masterArithmeticData masterFamily masterBridge.arithmeticAlignment

theorem MASTER_PLSI_IFF_FINITE_ARITHMETIC :
    GlobalConservation masterPLSIAdapter ↔ FiniteArithmeticBound masterArithmeticData :=
  masterFormalProperties.plsiIffFiniteArithmetic

theorem MASTER_EXHAUSTION_IFF_FINITE_ARITHMETIC :
    AHVRPNTUniversalResolventExhaustion masterReadout ↔
      FiniteArithmeticBound masterArithmeticData :=
  masterFormalProperties.ahvrpntIffFiniteArithmetic

theorem MASTER_ARITHMETIC_GRAND_IFF_INVERSE_ENERGY :
    GRAND_RH masterArithmeticData ↔
      ∀ D : masterArithmeticData.Datum, InverseEnergyAt masterArithmeticData D :=
  masterFormalProperties.arithmeticAtlas.1

theorem MASTER_INVERSE_ENERGY_IFF_HARDY :
    (∀ D : masterArithmeticData.Datum, InverseEnergyAt masterArithmeticData D) ↔
      ∀ D : masterArithmeticData.Datum, HardyApproximationAt masterArithmeticData D :=
  masterFormalProperties.arithmeticAtlas.1.symm.trans
    masterFormalProperties.arithmeticAtlas.2.1

theorem MASTER_HARDY_IFF_GRAM :
    (∀ D : masterArithmeticData.Datum, HardyApproximationAt masterArithmeticData D) ↔
      ∀ D : masterArithmeticData.Datum, GramClosureAt masterArithmeticData D :=
  masterFormalProperties.arithmeticAtlas.2.1.symm.trans
    masterFormalProperties.arithmeticAtlas.2.2.1

theorem MASTER_GRAM_IFF_JENSEN :
    (∀ D : masterArithmeticData.Datum, GramClosureAt masterArithmeticData D) ↔
      ∀ D : masterArithmeticData.Datum, JensenClosureAt masterArithmeticData D :=
  masterFormalProperties.arithmeticAtlas.2.2.1.symm.trans
    masterFormalProperties.arithmeticAtlas.2.2.2.1

theorem MASTER_JENSEN_IFF_FINITE_ARITHMETIC :
    (∀ D : masterArithmeticData.Datum, JensenClosureAt masterArithmeticData D) ↔
      FiniteArithmeticBound masterArithmeticData :=
  masterFormalProperties.arithmeticAtlas.2.2.2.1.symm.trans
    masterFormalProperties.arithmeticAtlas.2.2.2.2

/-- This edge uses the registered HVR--Satake transport and unitary character data. -/
theorem MASTER_PLSI_IFF_GLOBAL_LOCAL :
    GlobalConservation masterPLSIAdapter ↔
      GLOBAL_LOCAL_PLSI_CONSERVATION masterPLSIAdapter masterBridge.localAdapter :=
  masterFormalProperties.globalIffGlobalLocal

/-- Preserve the quantitative joint certificate while replacing only its project node. -/
theorem JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_NODE
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (P : Prop)
    (hP : GRAND_RH_PLUS masterFamily ↔ P) :
    JointProjectCertificate A masterFamily ↔ TwinPrimeConjecture ∧ P :=
  (JOINT_CERTIFICATE_IFF_TPC_AND_GRAND A hA masterFamily).trans
    (and_congr Iff.rfl hP)

theorem JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_PLSI
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    JointProjectCertificate A masterFamily ↔
      TwinPrimeConjecture ∧ GlobalConservation masterPLSIAdapter :=
  JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_NODE A hA _ MASTER_PLSI_IFF_GRAND.symm

theorem JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_EXHAUSTION
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    JointProjectCertificate A masterFamily ↔
      TwinPrimeConjecture ∧ AHVRPNTUniversalResolventExhaustion masterReadout :=
  JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_NODE A hA _
    (MASTER_PLSI_IFF_GRAND.symm.trans MASTER_EXHAUSTION_IFF_PLSI.symm)

theorem JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_FINITE_ARITHMETIC
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    JointProjectCertificate A masterFamily ↔
      TwinPrimeConjecture ∧ FiniteArithmeticBound masterArithmeticData :=
  JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_NODE A hA _
    (MASTER_PLSI_IFF_GRAND.symm.trans MASTER_PLSI_IFF_FINITE_ARITHMETIC)

theorem JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_INVERSE_ENERGY
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    JointProjectCertificate A masterFamily ↔ TwinPrimeConjecture ∧
      ∀ D : masterArithmeticData.Datum, InverseEnergyAt masterArithmeticData D :=
  JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_NODE A hA _
    (MASTER_GRAND_IFF_ARITHMETIC_GRAND.trans MASTER_ARITHMETIC_GRAND_IFF_INVERSE_ENERGY)

theorem JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_HARDY
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    JointProjectCertificate A masterFamily ↔ TwinPrimeConjecture ∧
      ∀ D : masterArithmeticData.Datum, HardyApproximationAt masterArithmeticData D :=
  JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_NODE A hA _
    (MASTER_GRAND_IFF_ARITHMETIC_GRAND.trans masterFormalProperties.arithmeticAtlas.2.1)

theorem JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_GRAM
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    JointProjectCertificate A masterFamily ↔ TwinPrimeConjecture ∧
      ∀ D : masterArithmeticData.Datum, GramClosureAt masterArithmeticData D :=
  JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_NODE A hA _
    (MASTER_GRAND_IFF_ARITHMETIC_GRAND.trans masterFormalProperties.arithmeticAtlas.2.2.1)

theorem JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_JENSEN
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    JointProjectCertificate A masterFamily ↔ TwinPrimeConjecture ∧
      ∀ D : masterArithmeticData.Datum, JensenClosureAt masterArithmeticData D :=
  JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_NODE A hA _
    (MASTER_GRAND_IFF_ARITHMETIC_GRAND.trans
      masterFormalProperties.arithmeticAtlas.2.2.2.1)

theorem JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_GLOBAL_LOCAL
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    JointProjectCertificate A masterFamily ↔ TwinPrimeConjecture ∧
      GLOBAL_LOCAL_PLSI_CONSERVATION masterPLSIAdapter masterBridge.localAdapter :=
  JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_NODE A hA _
    (MASTER_PLSI_IFF_GRAND.symm.trans MASTER_PLSI_IFF_GLOBAL_LOCAL)

/-- This existing endpoint supplies only the project side of the joint certificate. -/
theorem REGISTERED_MASTER_GRAND_RH : GRAND_RH_PLUS masterFamily :=
  masterFormalProperties.family.grandRHPlus

theorem TPC_IFF_REGISTERED_MASTER_JOINT
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    TwinPrimeConjecture ↔ JointProjectCertificate A masterFamily :=
  TPC_IFF_JOINT_CERTIFICATE A hA masterFamily REGISTERED_MASTER_GRAND_RH

theorem TPC_IFF_CANONICAL_MASTER_JOINT :
    TwinPrimeConjecture ↔ JointProjectCertificate canonicalReadout masterFamily :=
  TPC_IFF_REGISTERED_MASTER_JOINT canonicalReadout canonicalReadout_exact

/-!
The historical Universal/Grand/Dedekind package selects different families.
Its own equivalences and existing literal-RH specialization are retained as a
separate route; no equality with `masterFamily` is inferred from their names.
-/

theorem HYPOTHESIZED_UNIVERSAL_GRAND_DEDEKIND_CHAIN :
    (UNIVERSAL_RH_PLUS Hypothesized.universalRHPlusFamily ↔
      GRAND_RH_PLUS Hypothesized.dedekindBridgeLanglandsFamily) ∧
    (GRAND_RH_PLUS Hypothesized.dedekindBridgeLanglandsFamily ↔
      DEDEKIND_RH Hypothesized.dedekindBridgeFamily) ∧
    (UNIVERSAL_RH_PLUS Hypothesized.universalRHPlusFamily ↔
      DEDEKIND_RH Hypothesized.dedekindBridgeFamily) :=
  Hypothesized.B_TIER_UNIVERSAL_GRAND_DEDEKIND_THREE_NODE_EQUIVALENCE

/-- The historical family already has an explicit literal-RH specialization axiom. -/
theorem HYPOTHESIZED_UNIVERSAL_RH_TO_PRINCIPAL_STRIP
    (hUniversal : UNIVERSAL_RH_PLUS Hypothesized.universalRHPlusFamily) :
    PrincipalStripRH := by
  have hGrand : GRAND_RH_PLUS Hypothesized.dedekindBridgeLanglandsFamily :=
    Hypothesized.A_TIERABLE_UNIVERSAL_RH_PLUS_IFF_GRAND_RH_PLUS.mp hUniversal
  exact NATIVE_RIEMANN_HYPOTHESIS_TO_PRINCIPAL_STRIP
    (Hypothesized.grandRHPlusRiemannSpecialization.nativeRH_of_grandRHPlus hGrand)

theorem REGISTERED_HYPOTHESIZED_PRINCIPAL_STRIP_RH : PrincipalStripRH :=
  HYPOTHESIZED_UNIVERSAL_RH_TO_PRINCIPAL_STRIP
    Hypothesized.HYPOTHESIZED_UNIVERSAL_RH_PLUS_FROM_DEDEKIND_ENDPOINT

end AttackOnTPC.ConjecturalClosure
