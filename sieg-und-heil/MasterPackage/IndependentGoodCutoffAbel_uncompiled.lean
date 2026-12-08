import MasterPackage.IndependentBoundaryGapEstimate_uncompiled
import MasterPackage.IndependentDensityOneSharpL1_uncompiled
import LanglandsAssembly.AHVRPNTOnlyGRHCore

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators

namespace MasterPackage.IndependentGoodCutoffAbel

open LanglandsAssembly AHVRPNTSharpCutoff
open IndependentBoundaryGapEstimate IndependentDensityOneSharpL1

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
Full moving-response L1 boundedness is not necessary for the existing
Abel prefix contraction. A uniformly bounded response on a set with
O(sqrt(A)) predecessor gaps suffices. The intervening critical-line
boundary increment has only logarithmic size, by the literal arithmetic
estimate. No bound on horizontal derivatives is required.
-/

def SqrtPredecessorCover (G : Set ℕ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ J : ℕ, ∃ R : ℕ, ∀ X : ℕ, R ≤ X →
    ∃ A : ℕ, A ∈ G ∧ J ≤ A ∧ A ≤ X ∧
      (X : ℝ)-(A : ℝ) ≤ K*Real.sqrt (A : ℝ)

theorem log_plus_one_normalized_tendsto_zero (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun X : ℕ =>
      (Real.log ((X+1 : ℕ) : ℝ)+1) /
        Real.rpow ((X+1 : ℕ) : ℝ) ε) atTop (𝓝 0) := by
  have hx : Tendsto (fun X : ℕ => ((X+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hl := (Real.isLittleO_log_rpow_atTop (r := ε) hε).tendsto_div_nhds_zero.comp hx
  have hi := (tendsto_rpow_neg_atTop hε).comp hx
  have hi' : Tendsto (fun X : ℕ => 1/Real.rpow ((X+1 : ℕ) : ℝ) ε)
      atTop (𝓝 0) := by
    apply hi.congr
    intro X
    simp [Function.comp_def,Real.rpow_neg (by positivity : 0 ≤ ((X+1 : ℕ) : ℝ)),one_div]
  simpa only [Function.comp_def,add_div,zero_add] using hl.add hi'

/-- The arithmetic gap error at a good predecessor is bounded, after
division by ANY fixed positive power of X. -/
theorem SCALED_BOUNDARY_GAP_LE
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T ε K : ℝ) (hT : 0 < T) (hε : 0 < ε) (hK : 0 ≤ K)
    (A X : ℕ) (hA : 1 ≤ A) (hAX : A ≤ X)
    (hgap : (X : ℝ)-(A : ℝ) ≤ K*Real.sqrt (A : ℝ)) :
    scaledBoundaryNorm χ T ε X ≤ scaledBoundaryNorm χ T ε A +
      (2*T*K) * ((Real.log ((X+1 : ℕ) : ℝ)+1) /
        Real.rpow ((X+1 : ℕ) : ℝ) ε) := by
  have hsa : 0 < Real.sqrt (A : ℝ) := Real.sqrt_pos.2
    (by exact_mod_cast (show 0 < A by omega))
  have hl : 0 ≤ Real.log ((X+1 : ℕ) : ℝ)+1 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ ((X+1 : ℕ) : ℝ) by
      exact_mod_cast (show 1 ≤ X+1 by omega))
    linarith
  have hgap' : ((X : ℝ)-(A : ℝ)) *
      ((Real.log ((X+1 : ℕ) : ℝ)+1)/Real.sqrt (A : ℝ)) ≤
        K*(Real.log ((X+1 : ℕ) : ℝ)+1) := by
    calc
      _ ≤ (K*Real.sqrt (A : ℝ)) *
          ((Real.log ((X+1 : ℕ) : ℝ)+1)/Real.sqrt (A : ℝ)) :=
        mul_le_mul_of_nonneg_right hgap (div_nonneg hl hsa.le)
      _ = _ := by field_simp [hsa.ne'] <;> ring
  have hb := LITERAL_BOUNDARY_L1_GAP_BOUND χ T hT A X hA hAX
  have hlocal : localL1 (boundarySum χ X) T ≤
      localL1 (boundarySum χ A) T + (2*T*K)*(Real.log ((X+1 : ℕ) : ℝ)+1) := by
    have hh := mul_le_mul_of_nonneg_left hgap' (by positivity : 0 ≤ 2*T)
    nlinarith only [hb,hh]
  have hdX : 0 < Real.rpow ((X+1 : ℕ) : ℝ) ε :=
    Real.rpow_pos_of_pos (by positivity) _
  have hdA : 0 < Real.rpow ((A+1 : ℕ) : ℝ) ε :=
    Real.rpow_pos_of_pos (by positivity) _
  have hpow : Real.rpow ((A+1 : ℕ) : ℝ) ε ≤ Real.rpow ((X+1 : ℕ) : ℝ) ε :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hAX 1) hε.le
  have hnon : 0 ≤ localL1 (boundarySum χ A) T := by
    unfold localL1
    exact MeasureTheory.integral_nonneg (fun _ => abs_nonneg _)
  unfold scaledBoundaryNorm
  calc
    _ ≤ (localL1 (boundarySum χ A) T +
        (2*T*K)*(Real.log ((X+1 : ℕ) : ℝ)+1)) /
        Real.rpow ((X+1 : ℕ) : ℝ) ε :=
      div_le_div_of_nonneg_right hlocal hdX.le
    _ = localL1 (boundarySum χ A) T / Real.rpow ((X+1 : ℕ) : ℝ) ε +
        (2*T*K)*((Real.log ((X+1 : ℕ) : ℝ)+1) /
          Real.rpow ((X+1 : ℕ) : ℝ) ε) := by rw [add_div,mul_div_assoc]
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left hnon hdA hpow) _

/-- Apply the exact native moving-Abel contraction at a GOOD predecessor
and absorb the intervening boundary gap in its constant term. The running
prefix M at X is also a valid prefix bound at the earlier A. -/
theorem GOOD_CUTOFF_L1_AND_SQRT_COVER_TO_SUBPOLYNOMIAL
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (G : Set ℕ)
    (hCover : SqrtPredecessorCover G) (hL1 : LocalL1On χ G)
    (P : MovingAbelControl χ) :
    SubpolynomialCancellation χ := by
  obtain ⟨K,hK,hcover⟩ := hCover
  intro T hT ε hε
  obtain ⟨B,hB,hb⟩ := hL1 T hT
  obtain ⟨N,A,D,hA,hD,hest⟩ := P.estimate T hT ε hε
  obtain ⟨R,hR⟩ := hcover (max N 1)
  obtain ⟨J,hJ⟩ := (Metric.tendsto_atTop.mp
    (log_plus_one_normalized_tendsto_zero ε hε)) 1 zero_lt_one
  let C := A*B+D+2*T*K
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply CONTRACTING_PREFIX_ENVELOPE_BOUNDED (scaledBoundaryNorm χ T ε)
    (max R J) C hC
  intro X hX M hM hprefix
  obtain ⟨Y,hY,hYN,hYX,hgap⟩ := hR X ((le_max_left R J).trans hX)
  have hY1 := (le_max_right N 1).trans hYN
  have hYN' := (le_max_left N 1).trans hYN
  have hgood := hest Y hYN' M hM (fun m hm => hprefix m (hm.trans hYX))
  have hBgood := mul_le_mul_of_nonneg_left (hb Y hY) hA
  have hs := SCALED_BOUNDARY_GAP_LE χ T ε K hT hε hK Y X hY1 hYX hgap
  have hJ' := hJ X ((le_max_right R J).trans hX)
  rw [Real.dist_eq,sub_zero] at hJ'
  have hlog : (Real.log ((X+1 : ℕ) : ℝ)+1) /
      Real.rpow ((X+1 : ℕ) : ℝ) ε ≤ 1 :=
    (le_abs_self _).trans hJ'.le
  have hh := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2*T*K)
  dsimp [C]
  nlinarith only [hgood,hBgood,hs,hh]

/-- The already-present discrete Abel readout removes the explicit
moving-Abel provider from this receiving signature. -/
theorem NATIVE_GOOD_CUTOFF_L1_TO_SUBPOLYNOMIAL
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (G : Set ℕ)
    (hCover : SqrtPredecessorCover G) (hL1 : LocalL1On χ G) :
    SubpolynomialCancellation χ :=
  GOOD_CUTOFF_L1_AND_SQRT_COVER_TO_SUBPOLYNOMIAL χ G hCover hL1
    (AHVRPNTMovingAbelDiscreteReadoutClosure.MOVING_ABEL_CONTROL_NATIVE χ)

/-- Use the existing analytic lift and anchor without claiming full sharp
reconstruction or importing the standing AHVRPNT axiom as a premise. -/
theorem GOOD_CUTOFF_L1_TO_RIGHT_ZERO_EXCLUSION
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (G : Set ℕ)
    (hCover : SqrtPredecessorCover G) (hL1 : LocalL1On χ G)
    (P : FixedAbscissaTailControl χ) (H : HarmonicAnalyticLift χ)
    (hAnchor : completion χ 2 ≠ 0) :
    ∀ s : ℂ, (1/2 : ℝ) < s.re → completion χ s ≠ 0 := by
  have hsub := NATIVE_GOOD_CUTOFF_L1_TO_SUBPOLYNOMIAL χ G hCover hL1
  obtain ⟨L⟩ := H (SUBPOLYNOMIAL_SUM_TO_FIXED_ABSCISSA_CAUCHY χ P hsub)
  exact HARMONIC_EXTENSION_TO_ZERO_EXCLUSION (completion χ) L.extension
    (completion_differentiable χ) hAnchor L.analytic L.euler_identity

theorem GOOD_CUTOFF_L1_FAMILY_TO_LITERAL_GRH
    (G : Set ℕ) (hCover : SqrtPredecessorCover G)
    (hL1 : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → LocalL1On χ G)
    (P : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → FixedAbscissaTailControl χ)
    (H : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → HarmonicAnalyticLift χ)
    (hAnchor : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → completion χ 2 ≠ 0)
    (B : AHVRPNTOnlyGRHCore.PrimitiveCompletionBridge) :
    PoissonLelong.PrimitiveDirichletGRH := by
  apply AHVRPNTOnlyGRHCore.RIGHT_ZERO_EXCLUSION_TO_PRIMITIVE_DIRICHLET_GRH B
  intro q _ χ hp
  exact GOOD_CUTOFF_L1_TO_RIGHT_ZERO_EXCLUSION χ G hCover (hL1 q χ hp)
    (P q χ hp) (H q χ hp) (hAnchor q χ hp)

#print axioms SCALED_BOUNDARY_GAP_LE
#print axioms GOOD_CUTOFF_L1_AND_SQRT_COVER_TO_SUBPOLYNOMIAL
#print axioms NATIVE_GOOD_CUTOFF_L1_TO_SUBPOLYNOMIAL
#print axioms GOOD_CUTOFF_L1_FAMILY_TO_LITERAL_GRH

end MasterPackage.IndependentGoodCutoffAbel
