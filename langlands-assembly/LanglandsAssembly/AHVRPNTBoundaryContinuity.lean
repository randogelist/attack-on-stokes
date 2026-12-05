import LanglandsAssembly.AHVRPNTSharpCutoffDuality

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace LanglandsAssembly
namespace AHVRPNTBoundaryContinuity

open AHVRPNTSharpCutoff

/-!
# Continuity of the literal critical-boundary statistic

The local-L1 fixed-tail argument needs ordinary integrability of the critical
boundary functions.  They are finite prime sums plus, only for q=1, a compact
parameter-dependent interval integral.  The same dominated-continuity argument
already used for the moving response proves continuity directly on the critical
line.

No number-theoretic hypothesis occurs here.
-/

theorem criticalPoint_continuous :
    Continuous criticalPoint := by
  unfold criticalPoint
  fun_prop

private theorem finiteCriticalPrimeSum_continuous
    {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) :
    Continuous (fun t => primeSum χ X (criticalPoint t)) := by
  unfold primeSum
  apply continuous_finsetSum
  intro n hn
  by_cases h : n = 0
  · subst n
    simp only [LSeries.term_zero]
    exact continuous_const
  · simp only [LSeries.term_of_ne_zero h]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast h
    letI : NeZero (n : ℂ) := ⟨hn'⟩
    exact continuous_const.div₀
      ((Complex.continuous_const_cpow (n : ℂ)).comp
        criticalPoint_continuous)
      (fun t => Complex.cpow_ne_zero_iff.mpr (.inl hn'))

private theorem criticalPrincipalCorrection_continuous
    (X : ℕ) :
    Continuous (fun t : ℝ =>
      ∫ u in (1 : ℝ)..(X : ℝ),
        (u : ℂ) ^ (-criticalPoint t)) := by
  by_cases hX : X = 0
  · subst X
    have hden :
        ∀ t : ℝ, -criticalPoint t + 1 ≠ 0 := by
      intro t h
      have hh := congrArg Complex.re h
      norm_num [criticalPoint] at hh
    have he :
        (fun t : ℝ =>
          ∫ u in (1 : ℝ)..((0 : ℕ) : ℝ),
            (u : ℂ) ^ (-criticalPoint t)) =
        fun t : ℝ => (-1 : ℂ) / (-criticalPoint t + 1) := by
      funext t
      have hr : -1 < (-criticalPoint t).re := by
        norm_num [criticalPoint]
      rw [integral_cpow (Or.inl hr)]
      simp [Complex.zero_cpow (hden t)]
    rw [he]
    exact continuous_const.div₀
      (criticalPoint_continuous.neg.add continuous_const) hden
  · have hX1 : (1 : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (show 1 ≤ X by omega)
    apply intervalIntegral.continuous_of_dominated_interval
      (μ := volume) (bound := fun _ : ℝ => (1 : ℝ))
    · intro t
      have hm :
          Measurable (fun u : ℝ =>
            (u : ℂ) ^ (-criticalPoint t)) :=
        Complex.continuous_ofReal.measurable.pow measurable_const
      exact hm.aestronglyMeasurable
    · intro t
      apply Filter.Eventually.of_forall
      intro u hu
      rw [uIoc_of_le hX1] at hu
      have hu1 : 1 ≤ u := hu.1.le
      rw [Complex.norm_cpow_eq_rpow_re_of_pos
        (zero_lt_one.trans_le hu1)]
      apply Real.rpow_le_one_of_one_le_of_nonpos hu1
      rw [Complex.neg_re]
      norm_num [criticalPoint]
    · exact intervalIntegrable_const
    · apply Filter.Eventually.of_forall
      intro u hu
      rw [uIoc_of_le hX1] at hu
      have hu0 : 0 < u := zero_lt_one.trans hu.1
      letI : NeZero (u : ℂ) :=
        ⟨Complex.ofReal_ne_zero.mpr hu0.ne'⟩
      exact
        (Complex.continuous_const_cpow (u : ℂ)).comp
          criticalPoint_continuous.neg

theorem correctedCriticalPrimeSum_continuous
    {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) :
    Continuous (fun t =>
      correctedPrimeSum χ X (criticalPoint t)) := by
  unfold correctedPrimeSum
  by_cases hq : q = 1
  · simp only [if_pos hq]
    exact
      (finiteCriticalPrimeSum_continuous χ X).sub
        (criticalPrincipalCorrection_continuous X)
  · simp only [if_neg hq, sub_zero]
    exact finiteCriticalPrimeSum_continuous χ X

/-- Public continuity theorem for the literal critical boundary response. -/
theorem BOUNDARY_SUM_CONTINUOUS
    {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) :
    Continuous (boundarySum χ X) := by
  unfold boundarySum
  exact
    Complex.continuous_re.comp
      (correctedCriticalPrimeSum_continuous χ X)

/-- Hence every boundary statistic is integrable on the compact local window. -/
theorem BOUNDARY_SUM_INTEGRABLE_ON_Icc
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X : ℕ) (T : ℝ) :
    IntegrableOn (boundarySum χ X) (Icc (-T) T) :=
  (BOUNDARY_SUM_CONTINUOUS χ X).continuousOn.integrableOn_Icc

/-- Its absolute value is integrable on the same local window. -/
theorem ABS_BOUNDARY_SUM_INTEGRABLE_ON_Icc
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X : ℕ) (T : ℝ) :
    IntegrableOn (fun t => |boundarySum χ X t|)
      (Icc (-T) T) :=
  (BOUNDARY_SUM_INTEGRABLE_ON_Icc χ X T).abs

end AHVRPNTBoundaryContinuity
end LanglandsAssembly
