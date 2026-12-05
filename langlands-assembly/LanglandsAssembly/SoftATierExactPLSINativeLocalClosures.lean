import LanglandsAssembly.SoftATierExactPLSIFourierFrontier
import LanglandsAssembly.GrandRHNativeDensity
import LanglandsAssembly.SoftATierExactPLSIBalancedMomentCompleteness

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierExactPLSINativeLocalClosures

open ExactATierableEndpointReuseAssembly
open GrandRHArithmeticSkeleton
open GrandRHAxiomTransport
open GrandRHFourierClosure
open GrandRHNativeCircle
open PoissonLelongTopLevel
open PLSIAxiomatic
open SoftATierExactPLSIMasterClosure
open SoftATierExactPLSIRadialCompleteness
open SoftATierExactPLSIBalancedMomentCompleteness

/-!
# Native local closures for the exact PLSI spine

Two formerly external local interfaces are closed here without introducing a
new selected axiom.

1. `GrandRHNativeDensity` constructs the positive circle-moment measure from
   weighted summability.  The old density-series exchange parameter is no
   longer needed to place circle moments in the selected Fourier core.
2. A nonzero Satake radial displacement forces strict balanced-power-mass
   excess already at the fixed power `k = 1`.  Thus radial completeness implies
   balanced-moment completeness without a separate amplification provider.

These are local formal closures only.  They do not construct the global radial
completeness condition, a completed-L provider, or any RH/Ramanujan inhabitant.
-/

/-- Exact master-provider type used by the local closure package. -/
abbrev MasterPackage :=
  SoftATierExactPLSIMasterClosure.ExactMasterBridgePackage

/-- Exact selected Grand family. -/
abbrev selectedGrandFamily : LanglandsFamily :=
  ExactATierableEndpointReuseAssembly.exactProjectLanglandsFamily

/-- Exact registered Bernstein-growth HVR endpoint. -/
abbrev selectedHVRBernstein : HVRBernsteinGrowth :=
  ExactATierableEndpointReuseAssembly.registeredProjectEndpoints.native.hvrBernstein

/-- The legacy and native-density automorphic circle-moment predicates are
literally the same proposition. -/
theorem legacyCircleMoments_iff_nativeCircleMoments
    (A : AutomorphicData) :
    SoftATierExactPLSIFourierFrontier.AutomorphicCircleMoments A ↔
      GrandRHNativeDensity.AutomorphicCircleMoments A :=
  Iff.rfl

/-- Circle moments are natively equivalent to weighted L2, with no density
exchange parameter. -/
theorem automorphicCircleMoments_iff_weightedL2_native
    (A : AutomorphicData) :
    SoftATierExactPLSIFourierFrontier.AutomorphicCircleMoments A ↔
      GrandRHNativeCircle.AutomorphicWeightedL2 A :=
  (legacyCircleMoments_iff_nativeCircleMoments A).trans
    (GrandRHNativeDensity.automorphicCircleMoments_iff_weightedL2 A)

/-- Fourier criteria already normalized to the Grand-RH-plus pivot, now
including native circle moments in the condition-free core. -/
structure NativeCoreFourierAtlas (M : MasterPackage) where
  inherited : SoftATierExactPLSIFourierFrontier.CoreFourierAtlas M
  circleMomentsIffGrand :
    SoftATierExactPLSIFourierFrontier.AutomorphicCircleMoments
        M.arithmeticData ↔
      GRAND_RH_PLUS selectedGrandFamily

/-- Construct the native Fourier core without a density-exchange provider. -/
def nativeCoreFourierAtlas (M : MasterPackage) :
    NativeCoreFourierAtlas M :=
  { inherited := SoftATierExactPLSIFourierFrontier.coreFourierAtlas M
    circleMomentsIffGrand :=
      (automorphicCircleMoments_iff_weightedL2_native
        M.arithmeticData).trans
        (SoftATierExactPLSIFourierFrontier.coreFourierAtlas M).
          weightedL2IffGrand }

/-- Any theorem-only Fourier criterion may now be used as an anchor without a
separate density-exchange argument. -/
inductive NativeFourierAnchor (M : MasterPackage) : Type
  | weightedL1
      (h : AutomorphicWeightedL1 M.arithmeticData)
  | weightedL2
      (h : GrandRHNativeCircle.AutomorphicWeightedL2 M.arithmeticData)
  | positiveToeplitz
      (h : SoftATierExactPLSIFourierFrontier.AutomorphicPositiveToeplitz
        M.arithmeticData)
  | registeredHVR
      (h : AutomorphicHVRTransfer M.arithmeticData selectedHVRBernstein)
  | circleMoments
      (h : SoftATierExactPLSIFourierFrontier.AutomorphicCircleMoments
        M.arithmeticData)

/-- Normalize any native Fourier anchor to the selected Grand-RH-plus pivot. -/
def grandRHPlusOfNativeFourierAnchor
    (M : MasterPackage) (h : NativeFourierAnchor M) :
    GRAND_RH_PLUS selectedGrandFamily := by
  let A : NativeCoreFourierAtlas M := nativeCoreFourierAtlas M
  cases h with
  | weightedL1 h => exact A.inherited.weightedL1IffGrand.mp h
  | weightedL2 h => exact A.inherited.weightedL2IffGrand.mp h
  | positiveToeplitz h => exact A.inherited.positiveToeplitzIffGrand.mp h
  | registeredHVR h => exact A.inherited.registeredHVRIffGrand.mp h
  | circleMoments h => exact A.circleMomentsIffGrand.mp h

/-- Reconstruct the complete proof-carrying exact master from a native Fourier
anchor. -/
def formalPropertiesOfNativeFourierAnchor
    (M : MasterPackage) (h : NativeFourierAnchor M) :
    SoftATierExactPLSIMasterClosure.FormalProperties M :=
  SoftATierExactPLSIMasterClosure.formalPropertiesOfGrandRHPlus
    M (grandRHPlusOfNativeFourierAnchor M h)

/-- A native Fourier anchor closes literal completed RH when the existing
completed-L extension is supplied. -/
theorem completedRH_of_nativeFourierAnchor
    (M : MasterPackage)
    (C : SoftATierExactPLSIFourierFrontier.CompletedFourierExtension M)
    (h : NativeFourierAnchor M) :
    GRAND_RH_COMPLETED C.completedData :=
  (SoftATierExactPLSIFourierFrontier.completedRH_iff_grandRHPlus M C).2
    (grandRHPlusOfNativeFourierAnchor M h)

/-- A native Fourier anchor also reaches the covered completed automorphic
universe. -/
theorem completedRHOn_of_nativeFourierAnchor
    (M : MasterPackage)
    (C : SoftATierExactPLSIFourierFrontier.CompletedFourierExtension M)
    (h : NativeFourierAnchor M) :
    GRAND_RH_COMPLETED_ON C.universe :=
  SoftATierExactPLSIFourierFrontier.completedRHOn_of_grandRHPlus M C
    (grandRHPlusOfNativeFourierAnchor M h)

private theorem balancedTermIdentity (r : ℝ) (hr : r ≠ 0) :
    r ^ 2 + (r⁻¹) ^ 2 = 2 + (r - r⁻¹) ^ 2 := by
  field_simp [hr]
  <;> ring

private theorem two_le_balancedTerm (r : ℝ) (hr : r ≠ 0) :
    (2 : ℝ) ≤ r ^ 2 + (r⁻¹) ^ 2 := by
  rw [balancedTermIdentity r hr]
  nlinarith [sq_nonneg (r - r⁻¹)]

private theorem two_lt_balancedTerm
    (r : ℝ) (hr : 0 < r) (hrOne : r ≠ 1) :
    (2 : ℝ) < r ^ 2 + (r⁻¹) ^ 2 := by
  rw [balancedTermIdentity r hr.ne']
  have hdelta : r - r⁻¹ ≠ 0 := by
    intro hzero
    have heq : r = r⁻¹ := sub_eq_zero.mp hzero
    have hsquare : r ^ 2 = 1 := by
      calc
        r ^ 2 = r * r := by ring
        _ = r⁻¹ * r := congrArg (fun x : ℝ => x * r) heq
        _ = 1 := inv_mul_cancel₀ hr.ne'
    rcases (sq_eq_one_iff).mp hsquare with h | h
    · exact hrOne h
    · linarith
  nlinarith [sq_pos_of_ne_zero hdelta]

private theorem norm_ne_one_of_radial_pos
    (S : SatakeDatum) (j : Fin S.rank)
    (h : 0 < satakeRadialDisplacement S j) :
    ‖S.alpha j‖ ≠ 1 := by
  intro hOne
  have hz : satakeRadialDisplacement S j = 0 := by
    simp [satakeRadialDisplacement, hOne]
  rw [hz] at h
  exact (lt_irrefl 0) h

/-- The local radial-to-balanced amplification is automatic, with the fixed
witness `k = 1`. -/
theorem SATAKE_RADIAL_TO_BALANCED_MOMENT_AMPLIFICATION_NATIVE
    {V : Type} (S : V → SatakeDatum) :
    RadialToBalancedMomentAmplification S where
  amplify := by
    intro v j hradial
    refine ⟨1, ?_⟩
    let term : Fin (S v).rank → ℝ := fun i =>
      ‖(S v).alpha i‖ ^ 2 + (‖(S v).alpha i‖⁻¹) ^ 2
    have hle : ∀ i : Fin (S v).rank, (2 : ℝ) ≤ term i := by
      intro i
      have hpos : 0 < ‖(S v).alpha i‖ :=
        norm_pos_iff.mpr ((S v).alpha_ne_zero i)
      exact two_le_balancedTerm _ hpos.ne'
    have hj : (2 : ℝ) < term j := by
      have hpos : 0 < ‖(S v).alpha j‖ :=
        norm_pos_iff.mpr ((S v).alpha_ne_zero j)
      exact two_lt_balancedTerm _ hpos
        (norm_ne_one_of_radial_pos (S v) j hradial)
    have hsum :
        (∑ _i : Fin (S v).rank, (2 : ℝ)) <
          ∑ i : Fin (S v).rank, term i := by
      refine Finset.sum_lt_sum (fun i _ => hle i) ?_
      exact ⟨j, Finset.mem_univ j, hj⟩
    simpa [term, satakeBalancedPowerMass, mul_comm] using hsum

/-- Radial completeness therefore yields balanced-moment completeness without
an additional provider. -/
def nativeBalancedMomentCompletenessOfRadialCompleteness
    (F : LanglandsFamily) {V : Type} (S : V → SatakeDatum)
    (C : SatakeRadialCompleteness F S) :
    SatakeBalancedMomentCompleteness F S :=
  balancedMomentCompletenessOfRadialCompleteness
    F S C (SATAKE_RADIAL_TO_BALANCED_MOMENT_AMPLIFICATION_NATIVE S)

/-- The radial route factors through native balanced moments and closes the
same Grand-RH-plus/Ramanujan equivalence. -/
theorem GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_NATIVE_BALANCED_RADIAL_COMPLETENESS
    (M : MasterPackage)
    (C : SatakeRadialCompleteness selectedGrandFamily M.satake) :
    GRAND_RH_PLUS selectedGrandFamily ↔ RAMANUJAN_GL M.satake :=
  GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_BALANCED_MOMENT_COMPLETENESS
    M (nativeBalancedMomentCompletenessOfRadialCompleteness
      selectedGrandFamily M.satake C)

/-- The two theorem-only local closures as one replacement-oriented package. -/
structure NativeLocalClosurePackage (M : MasterPackage) where
  fourier : NativeCoreFourierAtlas M
  radialAmplification : RadialToBalancedMomentAmplification M.satake

/-- Construct the package for any exact master provider. -/
def nativeLocalClosurePackage (M : MasterPackage) :
    NativeLocalClosurePackage M where
  fourier := nativeCoreFourierAtlas M
  radialAmplification :=
    SATAKE_RADIAL_TO_BALANCED_MOMENT_AMPLIFICATION_NATIVE M.satake

/-- Selected witness: no density-exchange or radial-amplification axiom is
required on top of the existing exact master provider. -/
def selectedNativeLocalClosurePackage :
    NativeLocalClosurePackage exactMasterBridgePackage :=
  nativeLocalClosurePackage exactMasterBridgePackage

/-- Public Soft A-Tier witness for the two closed local frontiers. -/
theorem SOFT_A_TIER_EXACT_PLSI_NATIVE_LOCAL_CLOSURES :
    Nonempty (NativeLocalClosurePackage exactMasterBridgePackage) :=
  ⟨selectedNativeLocalClosurePackage⟩

end SoftATierExactPLSINativeLocalClosures
end LanglandsAssembly
