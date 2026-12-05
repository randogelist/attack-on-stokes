import LanglandsAssembly.GrandRHPoleRegularization

set_option autoImplicit false
noncomputable section

open scoped ENNReal NNReal Topology

namespace LanglandsAssembly
namespace GrandRHTaylorEquivalence

open GrandRHArithmeticSkeleton GrandRHTaylorObstruction
  GrandRHPoleRegularization GrandRHNativeCircle GrandRHNativeAAUR

/-!
# Reverse Taylor coefficient control by Cauchy expansion

The already compiled Taylor zero obstruction is complemented by
the actual Cauchy power-series expansion on closed subdisks.
No independently postulated Taylor growth field is needed in the
zero-free direction. The pole-aware continuation is kept explicit.
-/

theorem logarithmicTaylor_subexponential_of_zeroFree
    (F : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, F z ≠ 0) :
    Subexponential (logarithmicTaylor F) := by
  intro b hb
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  let r : ℝ≥0 := ⟨1 / b, by positivity⟩
  have hr0 : 0 < (r : ℝ) := by
    change 0 < 1 / b
    positivity
  have hr1 : (r : ℝ) < 1 := by
    change 1 / b < 1
    exact (div_lt_one₀ hb0).2 hb
  let R : ℝ≥0 := ⟨(1 + (r : ℝ)) / 2, by positivity⟩
  have hR0 : 0 < (R : ℝ) := by
    change 0 < (1 + (r : ℝ)) / 2
    linarith
  have hR1 : (R : ℝ) < 1 := by
    change (1 + (r : ℝ)) / 2 < 1
    linarith
  have hrR : (r : ℝ) < (R : ℝ) := by
    change (r : ℝ) < (1 + (r : ℝ)) / 2
    linarith
  let G : ℂ → ℂ := fun z => deriv F z / F z
  have hG : AnalyticOnNhd ℂ G (Metric.ball 0 1) :=
    hF.deriv.div hF hne
  have hd : DifferentiableOn ℂ G (Metric.closedBall 0 (R : ℝ)) := by
    intro z hz
    have hz' : z ∈ Metric.ball (0 : ℂ) 1 := by
      exact Metric.mem_ball.mpr
        ((Metric.mem_closedBall.mp hz).trans_lt hR1)
    exact (hG z hz').differentiableAt.differentiableWithinAt
  have hR : 0 < R := by exact_mod_cast hR0
  have hpR := hd.hasFPowerSeriesOnBall hR
  let p : FormalMultilinearSeries ℂ ℂ ℂ := logarithmicSeries F
  have hp : HasFPowerSeriesAt G p 0 :=
    (hG 0 (Metric.mem_ball_self (by norm_num))).hasFPowerSeriesAt
  have hrad : (R : ℝ≥0∞) ≤ p.radius := by
    have heq := hpR.hasFPowerSeriesAt.eq_formalMultilinearSeries hp
    rw [← heq]
    exact hpR.r_le
  have hrR' : (r : ℝ≥0∞) < (R : ℝ≥0∞) := by
    exact_mod_cast hrR
  have hr : 0 < r := by exact_mod_cast hr0
  obtain ⟨C, hC, hc⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hr
    (hrR'.trans_le hrad)
  refine ⟨C, hC.le, ?_⟩
  intro k
  have hck : ‖logarithmicTaylor F k‖ ≤ C / (r : ℝ) ^ k := by
    simpa only [p, logarithmicSeries, FormalMultilinearSeries.ofScalars_norm] using hc k
  calc
    _ ≤ C / (r : ℝ) ^ k := hck
    _ = C * b ^ k := by
      change C / (1 / b) ^ k = C * b ^ k
      rw [div_pow, one_pow, div_div_eq_mul_div, div_one]

/-- Scalar equivalence for any holomorphic function nonzero at the center.
The forward implication uses the existing native Taylor obstruction;
the reverse uses Cauchy expansion and coefficient bounds. -/
theorem logarithmicTaylor_subexponential_iff_zeroFree
    (F : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (h0 : F 0 ≠ 0) :
    Subexponential (logarithmicTaylor F) ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1, F z ≠ 0 := by
  constructor
  · intro h z hz hzero
    have hn : ‖z‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hz
    obtain ⟨b, hb, hbad⟩ :=
      logarithmicTaylor_obstruction_of_diskZero F hF h0 z hn hzero
    obtain ⟨C, hC, hc⟩ := h b hb
    obtain ⟨k, hk⟩ := hbad C hC
    exact (not_lt_of_ge (hc k)) hk
  · exact logarithmicTaylor_subexponential_of_zeroFree F hF

/-- All zeros of the actual regularized continuation in the Cayley
disk must come from genuine standard-L zeros in the right half of
the open critical strip. This is a separate exactness interface,
not an assertion that those zeros are absent. -/
def ContinuationDiskExactness (A : AutomorphicData)
    (P : CayleyHolomorphicContinuation A) : Prop :=
  ∀ (D : A.Datum) (w : ℂ), ‖w‖ < 1 →
    P.regularized D w = 0 →
    ∃ ρ : ℂ, NontrivialZero A D ρ ∧
      (1 : ℝ) / 2 < ρ.re ∧ primeCayley w = ρ

/-- The right-zero-free condition implies native Taylor coefficient
control, conditional only on the genuine continuation and its
exact zero readout. -/
theorem noRightZeroTaylorControl_of_continuation
    (A : AutomorphicData) (P : CayleyHolomorphicContinuation A)
    (E : ContinuationDiskExactness A P) :
    NoRightZeroTaylorControl A := by
  intro D hfree
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, P.regularized D z ≠ 0 := by
    intro z hz hzero
    have hn : ‖z‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hz
    obtain ⟨ρ, hρ, hr, _⟩ := E D z hn hzero
    exact hfree ρ hρ hr
  have h := logarithmicTaylor_subexponential_of_zeroFree
    (P.regularized D) (P.analytic D) hne
  have he : logarithmicTaylor (P.regularized D) = taylorCoefficient A D :=
    funext (continuation_taylor_eq A P D)
  rw [he] at h
  exact h

theorem GRAND_RH_iff_finiteArithmeticBound_of_continuation
    (A : AutomorphicData) (P : CayleyHolomorphicContinuation A)
    (E : ContinuationDiskExactness A P)
    (reflection : ZeroReflection A) (tail : ExponentialTail A) :
    GRAND_RH A ↔ FiniteArithmeticBound A :=
  GRAND_RH_iff_finiteArithmeticBound A
    { forward :=
        { reflection := reflection
          tail := tail
          obstruction := taylorObstruction_of_continuation A P }
      noRightZeroTaylorControl :=
        noRightZeroTaylorControl_of_continuation A P E }

end GrandRHTaylorEquivalence
end LanglandsAssembly
