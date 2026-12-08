import MasterPackage.IndependentDensityOneSharpL1_uncompiled

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory
open scoped Topology BigOperators

namespace MasterPackage.IndependentAveragedSharpDuality

open LanglandsAssembly AHVRPNTSharpCutoff
open IndependentCesaroWindowEdges IndependentCesaroMasterEdges
open IndependentStatisticalSharpEdges
open IndependentDensityOneSharpL1

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
Statistical convergence plus a uniform second-moment bound gives
Cesaro convergence in absolute error. Applied to literal compact
test statistics, it supplies ordinary weak reconstruction of the
averaged response. Native compact-test duality bounds the local L1
norm of that average, NOT the average of individual L1 norms and
NOT uniform local L1 control of every cutoff.
-/

def CutoffSecondMomentBound (f : ℕ → ℝ) (b : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ,
    prefixMean (fun r => (f r-b)^2) X ≤ C

theorem prefixMean_const (c : ℝ) (X : ℕ) :
    prefixMean (fun _ => c) X = c := by
  unfold prefixMean
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  field_simp [show (X : ℝ)+1 ≠ 0 by positivity]

theorem prefixMean_mul_const (f : ℕ → ℝ) (c : ℝ) (X : ℕ) :
    prefixMean (fun r => c*f r) X = c*prefixMean f X := by
  unfold prefixMean
  rw [← Finset.mul_sum]
  ring

/-- Bounded second moments suppress the sparse but arbitrarily large
outliers that statistical convergence by itself cannot control. -/
theorem STATISTICAL_AND_SECOND_MOMENT_TO_MEAN_ABSOLUTE_ZERO
    (f : ℕ → ℝ) (b : ℝ) (hs : StatisticalLimit f b)
    (h2 : CutoffSecondMomentBound f b) :
    CesaroZero (fun r => |f r-b|) := by
  obtain ⟨C,hC,hbound⟩ := h2
  change Tendsto (prefixMean (fun r => |f r-b|)) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let L : ℝ := 1+4*C/ε
  have hL : 0 < L := by dsimp [L]; positivity
  have hCL : C/L ≤ ε/4 := by
    apply (div_le_iff₀ hL).mpr
    dsimp [L]
    have he : ε*(1+4*C/ε)/4 = ε/4+C := by
      field_simp [hε.ne'] <;> ring
    rw [show ε/4*(1+4*C/ε) = ε*(1+4*C/ε)/4 by ring,he]
    linarith
  have hδ : 0 < ε/4 := by linarith
  have hstat : Tendsto (prefixMean (exceptionIndicator f b (ε/4)))
      atTop (𝓝 0) := hs _ hδ
  obtain ⟨R,hR⟩ := (Metric.tendsto_atTop.mp hstat)
    (ε/(4*L)) (by positivity)
  have hpt (r : ℕ) : |f r-b| ≤
      ε/4 + L*exceptionIndicator f b (ε/4) r + (f r-b)^2/L := by
    have hsq : 0 ≤ (f r-b)^2/L := div_nonneg (sq_nonneg _) hL.le
    by_cases hr : ε/4 ≤ dist (f r) b
    · rw [exceptionIndicator,if_pos hr,mul_one]
      by_cases hsmall : |f r-b| ≤ L
      · linarith
      · have hb : L ≤ |f r-b| := (lt_of_not_ge hsmall).le
        have hm := mul_le_mul_of_nonneg_right hb (abs_nonneg (f r-b))
        have hd : |f r-b| ≤ (f r-b)^2/L := by
          apply (le_div_iff₀ hL).mpr
          rw [← sq_abs (f r-b)]
          nlinarith only [hm]
        linarith
    · rw [exceptionIndicator,if_neg hr,mul_zero,add_zero]
      have hh := lt_of_not_ge hr
      rw [Real.dist_eq] at hh
      linarith
  refine ⟨R, ?_⟩
  intro X hX
  have hp := prefixMean_mono hpt X
  rw [prefixMean_add,prefixMean_add,prefixMean_const,prefixMean_mul_const,
    prefixMean_div_const] at hp
  have hb := div_le_div_of_nonneg_right (hbound X) hL.le
  have hh := hR X hX
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    (prefixMean_nonneg _ (exceptionIndicator_nonneg f b (ε/4)) X)] at hh
  have ht : L*prefixMean (exceptionIndicator f b (ε/4)) X < ε/4 := by
    have h := (lt_div_iff₀ (show 0 < 4*L by positivity)).mp hh
    nlinarith only [h]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    (prefixMean_nonneg _ (fun r => abs_nonneg (f r-b)) X)]
  linarith only [hp,hb,hCL,ht,hε]

theorem prefixMean_sub_const (f : ℕ → ℝ) (b : ℝ) (X : ℕ) :
    prefixMean (fun r => f r-b) X = prefixMean f X-b := by
  unfold prefixMean
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one]
  field_simp [show (X : ℝ)+1 ≠ 0 by positivity]
  <;> ring

theorem PREFIX_MEAN_ERROR_LE_MEAN_ABSOLUTE (f : ℕ → ℝ) (b : ℝ) (X : ℕ) :
    |prefixMean f X-b| ≤ prefixMean (fun r => |f r-b|) X := by
  rw [← prefixMean_sub_const]
  unfold prefixMean
  rw [abs_div,abs_of_pos (by positivity : 0 < (X : ℝ)+1)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

theorem MEAN_ABSOLUTE_ZERO_TO_MEAN_LIMIT (f : ℕ → ℝ) (b : ℝ)
    (h : CesaroZero (fun r => |f r-b|)) :
    Tendsto (prefixMean f) atTop (𝓝 b) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R,hR⟩ := (Metric.tendsto_atTop.mp h) ε hε
  refine ⟨R,fun X hX => ?_⟩
  have hh := hR X hX
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    (prefixMean_nonneg _ (fun r => abs_nonneg (f r-b)) X)] at hh
  rw [Real.dist_eq]
  exact (PREFIX_MEAN_ERROR_LE_MEAN_ABSOLUTE f b X).trans_lt hh

theorem STATISTICAL_AND_SECOND_MOMENT_TO_MEAN_LIMIT
    (f : ℕ → ℝ) (b : ℝ) (hs : StatisticalLimit f b)
    (h2 : CutoffSecondMomentBound f b) :
    Tendsto (prefixMean f) atTop (𝓝 b) :=
  MEAN_ABSOLUTE_ZERO_TO_MEAN_LIMIT f b
    (STATISTICAL_AND_SECOND_MOMENT_TO_MEAN_ABSOLUTE_ZERO f b hs h2)

def averagedResponse {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X : ℕ) (t : ℝ) : ℝ :=
  prefixMean (fun r => approxResponse χ r t) X

theorem averagedResponse_continuous {q : ℕ}
    (χ : DirichletCharacter ℂ q) (X : ℕ) :
    Continuous (averagedResponse χ X) := by
  unfold averagedResponse prefixMean
  exact (continuous_finsetSum _ (fun r _ => AHVRPNT_APPROX_RESPONSE_CONTINUOUS χ r)).div_const _

/-- Exact averaging commutation for the literal compactly supported test
integrals. Each finite-cutoff integrand is genuinely integrable. -/
theorem AVERAGED_RESPONSE_TEST_IDENTITY {q : ℕ}
    (χ : DirichletCharacter ℂ q) (X : ℕ) (f : TestFunction) :
    weightedStatistic (averagedResponse χ X) f =
      prefixMean (fun r => primeStatistic χ r f) X := by
  have hi (r : ℕ) :
      Integrable (fun t => f t*approxResponse χ r t) :=
    (f.continuous.mul (AHVRPNT_APPROX_RESPONSE_CONTINUOUS χ r))
      .integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  unfold weightedStatistic averagedResponse primeStatistic prefixMean
  have hfun :
      (fun t => f t*((∑ r ∈ Finset.range (X+1), approxResponse χ r t)/((X : ℝ)+1))) =
      (fun t => ((X : ℝ)+1)⁻¹ *
        ∑ r ∈ Finset.range (X+1), f t*approxResponse χ r t) := by
    funext t
    rw [← Finset.mul_sum]
    ring
  rw [hfun,integral_const_mul,integral_finset_sum _ (fun r _ => hi r)]
  rw [← Finset.mul_sum]
  ring

def MeanSharpReconstruction : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ f : TestFunction,
      Tendsto (fun X => weightedStatistic (averagedResponse χ X) f)
        atTop (𝓝 (zeroStatistic χ f))

def SharpCutoffSecondMomentBounds : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ f : TestFunction,
      CutoffSecondMomentBound (fun r => primeStatistic χ r f) (zeroStatistic χ f)

theorem STATISTICAL_SHARP_AND_SECOND_MOMENTS_TO_MEAN_SHARP
    (h : StatisticalSharpReconstruction)
    (h2 : SharpCutoffSecondMomentBounds) : MeanSharpReconstruction := by
  intro q _ χ hp f
  simpa only [AVERAGED_RESPONSE_TEST_IDENTITY] using
    STATISTICAL_AND_SECOND_MOMENT_TO_MEAN_LIMIT
      (fun r => primeStatistic χ r f) (zeroStatistic χ f)
      (h q χ hp f) (h2 q χ hp f)

/-- Native Banach-Steinhaus on the averaged response. This is only
L1 boundedness of the response averaged before taking absolute values. -/
theorem MEAN_SHARP_TO_AVERAGED_LOCAL_L1
    (h : MeanSharpReconstruction) :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 ≤ C ∧
        ∀ X : ℕ, localL1 (averagedResponse χ X) T ≤ C := by
  intro q _ χ hp T hT
  let D : ℕ → BoundedContinuousFunction ℝ ℝ →L[ℝ] ℝ :=
    fun X => compactWeightedCLM (compactCutoff T)
      (averagedResponse χ X) (averagedResponse_continuous χ X)
  have hEval (X : ℕ) (g : BoundedContinuousFunction ℝ ℝ) :
      D X g = weightedStatistic (averagedResponse χ X) (compactCutoffTest T g) := by
    dsimp only [D]
    rw [compactWeightedCLM_apply]
    unfold weightedStatistic
    congr 1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    change g t*(compactCutoff T t*averagedResponse χ X t) =
      (compactCutoff T t*g t)*averagedResponse χ X t
    ring
  have hb : ∀ g : BoundedContinuousFunction ℝ ℝ, ∃ C : ℝ,
      ∀ X : ℕ, ‖D X g‖ ≤ C := by
    intro g
    have ht : Tendsto (fun X => D X g) atTop
        (𝓝 (zeroStatistic χ (compactCutoffTest T g))) := by
      simpa only [hEval] using h q χ hp (compactCutoffTest T g)
    obtain ⟨C,hC⟩ := (isBounded_iff_forall_norm_le).mp
      (Metric.isBounded_range_of_tendsto _ ht)
    exact ⟨C,fun X => hC _ ⟨X,rfl⟩⟩
  obtain ⟨C,hC⟩ := banach_steinhaus (g := D) hb
  refine ⟨Real.pi*max C 0,mul_nonneg Real.pi_pos.le (le_max_right C 0), ?_⟩
  intro X
  exact (COMPACT_TEST_L1_LE_OPERATOR_NORM (averagedResponse χ X)
    (averagedResponse_continuous χ X) T).trans
    (mul_le_mul_of_nonneg_left ((hC X).trans (le_max_left C 0)) Real.pi_pos.le)

#print axioms STATISTICAL_AND_SECOND_MOMENT_TO_MEAN_ABSOLUTE_ZERO
#print axioms AVERAGED_RESPONSE_TEST_IDENTITY
#print axioms STATISTICAL_SHARP_AND_SECOND_MOMENTS_TO_MEAN_SHARP
#print axioms MEAN_SHARP_TO_AVERAGED_LOCAL_L1

end MasterPackage.IndependentAveragedSharpDuality
