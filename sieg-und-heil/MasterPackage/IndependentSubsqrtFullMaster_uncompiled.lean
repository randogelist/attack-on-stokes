import MasterPackage.IndependentMovingSharpShortGap_uncompiled
import MasterPackage.IndependentDirectBoundaryGRH_uncompiled

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators CompactlySupported

namespace MasterPackage.IndependentSubsqrtFullMaster

open LanglandsAssembly AHVRPNTSharpCutoff
open SectorIdentity SectorIdentityMinimal MomentBKQRRib
open IndependentMovingSharpShortGap IndependentGoodCutoffAbel
open IndependentDensityOneSharpL1 IndependentSubsqrtSharpFrontdoor
open IndependentDenseOnePointEdges IndependentGlobalZeroDefectEdges
open IndependentNormalizedMasterClosure IndependentGramMasterObstructions
open IndependentOnePointTauberian IndependentCesaroMasterEdges
open NativeCayleyMinimalAX

/-! SOURCE PREPARED / UNCOMPILED. No new axiom.
The actual arithmetic short-gap oscillation replaces the previously
assumed one-point slow oscillation, at the stronger sub-square-root
cumulative Gram root. Neither a harmonic-lift provider nor a separate
arithmetic increment hypothesis is used in the capstone signature. -/

theorem compact_test_height (f : TestFunction) :
    ∃ T : ℝ, 0<T ∧ ∀ t : ℝ, f t≠0 → t∈Icc (-T) T := by
  have hc : IsCompact (tsupport (f : ℝ → ℝ)) := f.hasCompactSupport
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun t : ℝ => t) (tsupport (f : ℝ → ℝ)))
  let T := max C 1
  refine ⟨T,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro t ht
  have hs : t∈tsupport (f : ℝ → ℝ) :=
    subset_tsupport _ (show t∈Function.support (f : ℝ → ℝ) from ht)
  have hh := hC t hs
  rw [Real.norm_eq_abs] at hh
  exact abs_le.mp (hh.trans (le_max_left _ _))

/-- Uniform compact-height oscillation transfers to every literal compact
test, with no bound on its derivatives. -/
theorem SHARP_STATISTIC_SQRT_GAP_SMALL
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (f : TestFunction) (K ε : ℝ) (hK : 0≤K) (hε : 0<ε) :
    ∃ R : ℕ, ∀ A X : ℕ, R≤A → A≤X →
      (X:ℝ)-(A:ℝ)≤K*Real.sqrt (A:ℝ) →
      dist (primeStatistic χ X f) (primeStatistic χ A f)<ε := by
  obtain ⟨T,hT,hTf⟩ := compact_test_height f
  let C := ∫ t : ℝ, |f t|
  have hC : 0≤C := integral_nonneg (fun _ => abs_nonneg _)
  have hpi : 0<Real.pi⁻¹ := inv_pos.mpr Real.pi_pos
  let d := ε/(2*(1+Real.pi⁻¹*C))
  have hd : 0<d := by dsimp [d]; positivity
  obtain ⟨R,hR⟩ := MOVING_RESPONSE_SQRT_GAP_SMALL χ K T d hK hd
  refine ⟨R,?_⟩
  intro A X hA hAX hg
  have hi (r : ℕ) : Integrable (fun t => f t*approxResponse χ r t) :=
    (f.continuous.mul (AHVRPNT_APPROX_RESPONSE_CONTINUOUS χ r))
      .integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  have hbound : ‖∫ t : ℝ, f t*approxResponse χ X t-f t*approxResponse χ A t‖≤d*C := by
    have hh := norm_integral_le_of_norm_le
      (f.integrable.abs.const_mul d)
      (f := fun t => f t*approxResponse χ X t-f t*approxResponse χ A t)
      (Eventually.of_forall (fun t => by
        rw [←mul_sub,Real.norm_eq_abs,abs_mul]
        by_cases ht : f t=0
        · simp [ht]
        · have ht' := (hR A X hA hAX hg t (hTf t ht)).le
          calc
            _≤|f t|*d := mul_le_mul_of_nonneg_left ht' (abs_nonneg _)
            _=_ := by ring))
    simpa only [integral_const_mul,C] using hh
  have hsmall : Real.pi⁻¹*(d*C)<ε := by
    have hh : 0≤Real.pi⁻¹*C := mul_nonneg hpi.le hC
    have hden : 0<2*(1+Real.pi⁻¹*C) := by linarith
    have he : d*(2*(1+Real.pi⁻¹*C))=ε := by
      dsimp [d]
      field_simp [hden.ne']
    have hde : d+Real.pi⁻¹*(d*C)=ε/2 := by nlinarith only [he]
    linarith only [hde,hd,hε]
  rw [Real.dist_eq]
  unfold primeStatistic weightedStatistic
  rw [←mul_sub,abs_mul,abs_of_pos hpi,←integral_sub (hi X) (hi A),←Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hbound hpi.le).trans_lt hsmall

theorem SHORT_GAP_SHARP_LIMIT_ON_TO_FULL
    (G : Set ℕ) (hcover : SqrtPredecessorCover G)
    (hsharp : SharpLimitOn G) : AHVRPNT_UNCONDITIONAL := by
  obtain ⟨K,hK,hcover⟩ := hcover
  intro q _ χ hp f
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A0,hA0⟩ := SHARP_STATISTIC_SQRT_GAP_SMALL χ f K (ε/2) hK (by linarith)
  obtain ⟨A1,hA1⟩ := hsharp q χ hp f (ε/2) (by linarith)
  obtain ⟨R,hR⟩ := hcover (max A0 A1)
  refine ⟨R,?_⟩
  intro X hX
  obtain ⟨A,hAg,hA,hAX,hgap⟩ := hR X hX
  have h0 := hA0 A X ((le_max_left _ _).trans hA) hAX hgap
  have h1 := hA1 A ((le_max_right _ _).trans hA) hAg
  exact (dist_triangle (primeStatistic χ X f)
    (primeStatistic χ A f) (zeroStatistic χ f)).trans_lt (by linarith)

theorem SUBSQRT_GRAM_TO_LITERAL_SHARP
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop)
    (h : SubsqrtGramRoot (globalRepairedTower U AX P) cut) :
    AHVRPNT_UNCONDITIONAL := by
  obtain ⟨G,_,hcover,hsharp,_⟩ :=
    SUBSQRT_GRAM_TO_SHORT_GAP_SHARP_AND_LOCAL_L1 U AX P cut hc h
  exact SHORT_GAP_SHARP_LIMIT_ON_TO_FULL G hcover hsharp

theorem convergent_relative_slow_oscillation
    (f : ℕ → ℝ) (b : ℝ) (h : Tendsto f atTop (𝓝 b)) :
    RelativeSlowOscillation f := by
  intro ε hε
  obtain ⟨R,hR⟩ := (Metric.tendsto_atTop.mp h) (ε/2) (by linarith)
  refine ⟨1,zero_lt_one,R,?_⟩
  intro A X hA hAX _
  have hx := hR X (hA.trans hAX)
  have ha := hR A hA
  exact (dist_triangle (f X) b (f A)).trans_lt (by
    rw [dist_comm b (f A)]
    linarith only [hx,ha])

theorem LITERAL_SHARP_TO_ONEPOINT_OSCILLATION
    (P : ApproximateSharpPresentation) (h : AHVRPNT_UNCONDITIONAL) :
    OnePointSlowOscillation P := by
  have hcount := (SHARP_AHVRPNT_IFF_COUNTABLE_CONVERGENCE P).mp h
  intro m
  exact convergent_relative_slow_oscillation _ _ (hcount m)

theorem NATIVE_CAYLEY_SUBSQRT_GRAM_TO_MASTER
    (U : UniversalCompletedLFamily) (P : ApproximateSharpPresentation)
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (h : SubsqrtGramRoot (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P) cut) :
    MASTER_FORMULATION_AHVR_MINIMAL U NATIVE_CAYLEY_MINIMAL_AX_INPUTS :=
  (NATIVE_CAYLEY_MASTER_IFF_CESARO_GRAM_OF_SLOW_OSCILLATION U P cut hc
    (LITERAL_SHARP_TO_ONEPOINT_OSCILLATION P
      (SUBSQRT_GRAM_TO_LITERAL_SHARP U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P cut hc h))).mpr
    (SUBSQRT_ZERO_TO_CESARO_ZERO _ h)

theorem NATIVE_CAYLEY_SUBSQRT_GRAM_TO_FULL_GRAM_ZERO
    (U : UniversalCompletedLFamily) (P : ApproximateSharpPresentation)
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (h : SubsqrtGramRoot (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P) cut) :
    GramMasterRoot (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P) cut :=
  (NATIVE_CAYLEY_MASTER_IFF_GRAM_ZERO U P cut hc).mp
    (NATIVE_CAYLEY_SUBSQRT_GRAM_TO_MASTER U P cut hc h)

theorem NATIVE_CAYLEY_SUBSQRT_GRAM_TO_MASTER_AND_CHALLENGERS
    (U : UniversalCompletedLFamily) (P : ApproximateSharpPresentation)
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (h : SubsqrtGramRoot (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P) cut) :
    MASTER_PACKAGE_MINIMAL_AX U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
      (normalizedRepresentations (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P)) ∧
      CHALLENGERS U := by
  apply NATIVE_CAYLEY_SINGLE_HERGLOTZ_MASTER_AND_CHALLENGERS U P
  exact (NATIVE_CAYLEY_MASTER_IFF_SINGLE_INTERIOR_HERGLOTZ U P).mp
    (NATIVE_CAYLEY_SUBSQRT_GRAM_TO_MASTER U P cut hc h)

#print axioms SHARP_STATISTIC_SQRT_GAP_SMALL
#print axioms SHORT_GAP_SHARP_LIMIT_ON_TO_FULL
#print axioms SUBSQRT_GRAM_TO_LITERAL_SHARP
#print axioms NATIVE_CAYLEY_SUBSQRT_GRAM_TO_MASTER_AND_CHALLENGERS

end MasterPackage.IndependentSubsqrtFullMaster
