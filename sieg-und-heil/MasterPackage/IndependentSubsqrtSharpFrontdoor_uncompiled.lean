import MasterPackage.IndependentSubsqrtGramDensity_uncompiled
import LanglandsAssembly.AHVRPNTFixedTailEventualClosure
import LanglandsAssembly.AHVRPNTStandardCompletionBridge

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators

namespace MasterPackage.IndependentSubsqrtSharpFrontdoor

open LanglandsAssembly AHVRPNTSharpCutoff
open SectorIdentity SectorIdentityMinimal MomentBKQRRib
open IndependentNormalizedMasterClosure IndependentGlobalZeroDefectEdges
open IndependentDenseOnePointEdges IndependentGramMasterObstructions
open IndependentMovingGramRoot IndependentCesaroWindowEdges
open IndependentCesaroMasterEdges IndependentStatisticalSharpEdges
open IndependentDensityOneDiagonal IndependentDensityOneSharpL1
open IndependentGoodCutoffAbel IndependentSubsqrtGramDensity
open NativeCayleyMinimalAX

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
The sub-square-root cumulative Gram loss supplies a common dense good
cutoff set, then local L1 bounds on that set, full critical-boundary
subpolynomial cancellation, and native eventual fixed-abscissa Cauchy
control. The genuine harmonic lift is an explicit final analytic input
for literal primitive Dirichlet GRH. Neither the standing AHVRPNT axiom
nor full-sharp reconstruction is invoked by these source proofs.
-/

theorem SUBSQRT_ZERO_TO_CESARO_ZERO (f : ℕ → ℝ)
    (h : SubsqrtZero f) : CesaroZero f := by
  have hs : Tendsto (fun X : ℕ => Real.sqrt ((X+1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hi := tendsto_inv_atTop_zero.comp hs
  have ht : Tendsto (subsqrtMean f) atTop (𝓝 0) := h
  have hp := ht.mul hi
  have heq : (fun X : ℕ => subsqrtMean f X *
      (Real.sqrt ((X+1 : ℕ) : ℝ))⁻¹) = prefixMean f := by
    funext X
    have hpos : 0 < ((X+1 : ℕ) : ℝ) := by positivity
    have hs0 := Real.sqrt_pos.2 hpos
    have he : (Real.sqrt ((X+1 : ℕ) : ℝ))^2 = (X : ℝ)+1 := by
      simpa only [Nat.cast_add,Nat.cast_one] using Real.sq_sqrt hpos.le
    unfold subsqrtMean prefixMean
    rw [← he]
    field_simp [hs0.ne'] <;> ring
  change Tendsto (prefixMean f) atTop (𝓝 0)
  rw [← heq]
  simpa only [mul_zero,Function.comp_def] using hp

def SubsqrtGramRoot (M : HausdorffMomentData) (cut : ℕ → ℕ) : Prop :=
  SubsqrtZero (packedGramEnergy M cut)

/-- A single good set works for all primitive characters, all fixed
compact height windows, and all literal compact tests. -/
theorem SUBSQRT_GRAM_TO_SHORT_GAP_SHARP_AND_LOCAL_L1
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop)
    (h : SubsqrtGramRoot (globalRepairedTower U AX P) cut) :
    ∃ G : Set ℕ, DensityOne G ∧ SqrtPredecessorCover G ∧ SharpLimitOn G ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → LocalL1On χ G := by
  let M := globalRepairedTower U AX P
  obtain ⟨G,hd,hcover,hv⟩ := SUBSQRT_ZERO_TO_DENSE_GOOD_COVER
    (packedGramEnergy M cut)
    (movingGramEnergy_nonneg cut (packedMoment M) (packedTarget M)) h
  have hcoord := COORDINATE_LIMIT_ON_OF_GRAM_VANISHES_ON M cut hc G hv
  have hsharp := COORDINATE_LIMIT_ON_TO_SHARP_LIMIT_ON U AX P G hcoord
  exact ⟨G,hd,hcover,hsharp,DENSITY_ONE_SHARP_TO_LOCAL_L1_ON G hd hsharp⟩

theorem SUBSQRT_GRAM_TO_LITERAL_BOUNDARY_CANCELLATION
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop)
    (h : SubsqrtGramRoot (globalRepairedTower U AX P) cut) :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → SubpolynomialCancellation χ := by
  obtain ⟨G,_,hcover,_,hL1⟩ := SUBSQRT_GRAM_TO_SHORT_GAP_SHARP_AND_LOCAL_L1
    U AX P cut hc h
  intro q _ χ hp
  exact NATIVE_GOOD_CUTOFF_L1_TO_SUBPOLYNOMIAL χ G hcover (hL1 q χ hp)

theorem SUBSQRT_GRAM_TO_FIXED_ABSCISSA_CAUCHY
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop)
    (h : SubsqrtGramRoot (globalRepairedTower U AX P) cut) :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → FixedAbscissaCauchy χ := by
  intro q _ χ hp
  exact AHVRPNTFixedTailEventualClosure.SUBPOLYNOMIAL_SUM_TO_FIXED_ABSCISSA_CAUCHY_NATIVE
    χ (SUBSQRT_GRAM_TO_LITERAL_BOUNDARY_CANCELLATION U AX P cut hc h q χ hp)

theorem SUBSQRT_GRAM_AND_HARMONIC_LIFT_TO_LITERAL_GRH
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop)
    (H : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → HarmonicAnalyticLift χ)
    (h : SubsqrtGramRoot (globalRepairedTower U AX P) cut) :
    PoissonLelong.PrimitiveDirichletGRH := by
  apply AHVRPNTOnlyGRHCore.RIGHT_ZERO_EXCLUSION_TO_PRIMITIVE_DIRICHLET_GRH
    AHVRPNTStandardCompletionBridge.standardPrimitiveCompletionBridge
  intro q _ χ hp
  obtain ⟨L⟩ := H q χ hp
    (SUBSQRT_GRAM_TO_FIXED_ABSCISSA_CAUCHY U AX P cut hc h q χ hp)
  exact HARMONIC_EXTENSION_TO_ZERO_EXCLUSION (completion χ) L.extension
    (completion_differentiable χ)
    (AHVRPNTStandardCompletionBridge.completion_two_ne_zero χ)
    L.analytic L.euler_identity

/-- The arithmetic root gives the earlier five challengers, statistical
sharp reconstruction, and actual full-cutoff boundary cancellation. -/
theorem NATIVE_CAYLEY_SUBSQRT_GRAM_TO_FIVE_CHALLENGERS_AND_CANCELLATION
    (U : UniversalCompletedLFamily) (P : ApproximateSharpPresentation)
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (h : SubsqrtGramRoot (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P) cut) :
    CHALLENGER_UNIVERSAL_RH U ∧ CHALLENGER_DICKSON ∧
      CHALLENGER_HARDY_LITTLEWOOD ∧ CHALLENGER_TWIN_PRIME ∧
      CHALLENGER_STRONG_GOLDBACH ∧ StatisticalSharpReconstruction ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → SubpolynomialCancellation χ) := by
  have h5 := NATIVE_CAYLEY_CESARO_GRAM_TO_FIVE_CHALLENGERS_AND_STATISTICAL_SHARP
    U P cut hc (SUBSQRT_ZERO_TO_CESARO_ZERO _ h)
  exact ⟨h5.1,h5.2.1,h5.2.2.1,h5.2.2.2.1,h5.2.2.2.2.1,h5.2.2.2.2.2,
    SUBSQRT_GRAM_TO_LITERAL_BOUNDARY_CANCELLATION U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
      P cut hc h⟩

#print axioms SUBSQRT_GRAM_TO_SHORT_GAP_SHARP_AND_LOCAL_L1
#print axioms SUBSQRT_GRAM_TO_LITERAL_BOUNDARY_CANCELLATION
#print axioms SUBSQRT_GRAM_TO_FIXED_ABSCISSA_CAUCHY
#print axioms SUBSQRT_GRAM_AND_HARMONIC_LIFT_TO_LITERAL_GRH
#print axioms NATIVE_CAYLEY_SUBSQRT_GRAM_TO_FIVE_CHALLENGERS_AND_CANCELLATION

end MasterPackage.IndependentSubsqrtSharpFrontdoor
