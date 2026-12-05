import GoldbachConjecture.QuarterScaleArithmetic

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped BigOperators

namespace GoldbachConjecture.BinaryFourierNativeCandidate

open FiniteCore QuarterScaleArithmetic

/-!
Native source candidate for replacing the exact Fourier split adapter.
It imports the literal arithmetic definitions, not the Goldbach axiom layer.
No new axiom, sorry, or positivity hypothesis is used.
-/

private def primesBelow (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter Nat.Prime

private def pairWeight (p q : ℕ) : ℝ :=
  Real.log (p : ℝ) * Real.log (q : ℝ)

private def cosineTerm (N p q : ℕ) (α : ℝ) : ℝ :=
  pairWeight p q *
    Real.cos (2 * Real.pi * (((p : ℝ) + (q : ℝ) - (N : ℝ)) * α))

private theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem e_re (t : ℝ) : (e t).re = Real.cos (2 * Real.pi * t) := by
  exact Complex.exp_ofReal_mul_I_re _

/-- Literal real trigonometric expansion of the existing binary integrand. -/
theorem binaryIntegrand_eq_cosineSum (N : ℕ) (α : ℝ) :
    binaryIntegrand N α =
      ∑ p ∈ primesBelow N, ∑ q ∈ primesBelow N, cosineTerm N p q α := by
  classical
  have h :
      primeExponentialSum N α ^ 2 * e (-(N : ℝ) * α) =
        ∑ p ∈ primesBelow N, ∑ q ∈ primesBelow N,
          (pairWeight p q : ℂ) * e (((p : ℝ) + (q : ℝ) - (N : ℝ)) * α) := by
    simp only [primeExponentialSum, primesBelow, pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    have harg : ((p : ℝ) + (q : ℝ) - (N : ℝ)) * α =
        (p : ℝ) * α + (q : ℝ) * α + (-(N : ℝ) * α) := by ring
    rw [harg, e_add, e_add]
    simp only [pairWeight, Complex.ofReal_mul]
    ring
  unfold binaryIntegrand
  rw [h]
  simp only [Complex.re_sum, Complex.re_ofReal_mul, e_re, cosineTerm]

private theorem continuous_cosineTerm (N p q : ℕ) :
    Continuous (cosineTerm N p q) := by
  unfold cosineTerm
  fun_prop

theorem continuous_binaryIntegrand (N : ℕ) :
    Continuous (binaryIntegrand N) := by
  have h : binaryIntegrand N =
      fun α => ∑ p ∈ primesBelow N, ∑ q ∈ primesBelow N, cosineTerm N p q α :=
    funext (binaryIntegrand_eq_cosineSum N)
  rw [h]
  exact continuous_finsetSum _ (fun p _ =>
    continuous_finsetSum _ (fun q _ => continuous_cosineTerm N p q))

/-- The nonzero integer frequencies integrate to zero over one full period. -/
theorem integer_cosine_orthogonality (N p q : ℕ) :
    (∫ α in (0 : ℝ)..1,
      Real.cos (2 * Real.pi * (((p : ℝ) + (q : ℝ) - (N : ℝ)) * α))) =
      if p + q = N then 1 else 0 := by
  by_cases h : p + q = N
  · have hr : (p : ℝ) + (q : ℝ) = (N : ℝ) := by exact_mod_cast h
    simp [h, hr]
  · let c : ℝ := 2 * Real.pi * ((p : ℝ) + (q : ℝ) - (N : ℝ))
    have hr : (p : ℝ) + (q : ℝ) ≠ (N : ℝ) := by
      intro he
      apply h
      exact_mod_cast he
    have hc : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (sub_ne_zero.mpr hr)
    let k : ℤ := (p : ℤ) + (q : ℤ) - (N : ℤ)
    have hsin : Real.sin c = 0 := by
      have harg : c = ((2 * k : ℤ) : ℝ) * Real.pi := by
        dsimp [c, k]
        push_cast
        ring
      rw [harg, Real.sin_int_mul_pi]
    have hfun :
        (fun α : ℝ => Real.cos
          (2 * Real.pi * (((p : ℝ) + (q : ℝ) - (N : ℝ)) * α))) =
        fun α => Real.cos (c * α) := by
      funext α
      congr 1
      dsimp [c]
      ring
    rw [hfun, intervalIntegral.integral_comp_mul_left Real.cos hc,
      integral_cos]
    simp [h, hsin]

private theorem integral_cosineTerm (N p q : ℕ) :
    (∫ α in (0 : ℝ)..1, cosineTerm N p q α) =
      if p + q = N then pairWeight p q else 0 := by
  unfold cosineTerm
  rw [intervalIntegral.integral_const_mul, integer_cosine_orthogonality]
  by_cases h : p + q = N <;> simp [h]

private theorem innerPairSum (N p : ℕ) (hp : p ∈ primesBelow N) :
    (∑ q ∈ primesBelow N, if p + q = N then pairWeight p q else 0) =
      if (N - p).Prime then pairWeight p (N - p) else 0 := by
  classical
  have hp' := Finset.mem_filter.mp (show p ∈ (Finset.range N).filter Nat.Prime from hp)
  have hpN := Finset.mem_range.mp hp'.1
  have hp0 : 0 < p := hp'.2.pos
  by_cases h : (N - p).Prime
  · have hm : N - p ∈ primesBelow N :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩
    rw [if_pos h, Finset.sum_eq_single (N - p)]
    · simp [show p + (N - p) = N by omega]
    · intro q hq hne
      have hneq : p + q ≠ N := by omega
      simp [hneq]
    · intro hn
      exact (hn hm).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro q hq
    have hqprime := (Finset.mem_filter.mp
      (show q ∈ (Finset.range N).filter Nat.Prime from hq)).2
    have hneq : p + q ≠ N := by
      intro he
      have hqeq : q = N - p := by omega
      exact h (hqeq ▸ hqprime)
    simp [hneq]

/-- The double mode sum is precisely the existing ordered finite prime count. -/
theorem weightedCount_eq_modeSum (N : ℕ) :
    weightedCount N =
      ∑ p ∈ primesBelow N, ∑ q ∈ primesBelow N,
        if p + q = N then pairWeight p q else 0 := by
  classical
  have hf :
      (Finset.range N).filter (fun p => p.Prime ∧ (N - p).Prime) =
      (primesBelow N).filter (fun p => (N - p).Prime) := by
    ext p
    simp [primesBelow, and_assoc]
  calc
    weightedCount N =
        ∑ p ∈ primesBelow N,
          if (N - p).Prime then pairWeight p (N - p) else 0 := by
      unfold weightedCount
      rw [hf, Finset.sum_filter]
      rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      exact (innerPairSum N p hp).symm

/-- Fourier coefficient extraction, before the major/minor partition. -/
theorem integral_binaryIntegrand (N : ℕ) :
    (∫ α in (0 : ℝ)..1, binaryIntegrand N α) = weightedCount N := by
  classical
  simp only [binaryIntegrand_eq_cosineSum]
  rw [weightedCount_eq_modeSum, intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl (fun q _ => integral_cosineTerm N p q)
    · intro q hq
      exact (continuous_cosineTerm N p q).intervalIntegrable 0 1
  · intro p hp
    exact (continuous_finsetSum _ (fun q _ =>
      continuous_cosineTerm N p q)).intervalIntegrable 0 1

/-- Each major arc is measurable. The countable-union formulation is exactly
the integer-translate definition of the torus arcs in QuarterScaleArithmetic. -/
theorem measurableSet_majorArcs (N : ℕ) : MeasurableSet (majorArcs N) := by
  classical
  let cell (q a : ℕ) (k : ℤ) : Set ℝ :=
    {α | (1 ≤ q ∧ q ≤ quarterCutoff N ∧ a < q ∧ Nat.Coprime a q) ∧
      |α - (a : ℝ) / (q : ℝ) - (k : ℝ)| ≤
        (quarterCutoff N : ℝ) / ((q : ℝ) * (N : ℝ))}
  have hcell (q a : ℕ) (k : ℤ) : MeasurableSet (cell q a k) := by
    by_cases h : 1 ≤ q ∧ q ≤ quarterCutoff N ∧ a < q ∧ Nat.Coprime a q
    · simp only [cell, h, true_and]
      exact (isClosed_le (show Continuous (fun α : ℝ =>
        |α - (a : ℝ) / (q : ℝ) - (k : ℝ)|) from by fun_prop)
        continuous_const).measurableSet
    · simp [cell, h]
  have hsets : majorArcs N = period ∩ ⋃ q : ℕ, ⋃ a : ℕ, ⋃ k : ℤ, cell q a k := by
    ext α
    simp only [majorArcs, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iUnion, cell]
    constructor
    · rintro ⟨hp, q, a, hq1, hq2, ha, hcop, k, hk⟩
      exact ⟨hp, q, a, k, ⟨hq1, hq2, ha, hcop⟩, hk⟩
    · rintro ⟨hp, q, a, k, ⟨hq1, hq2, ha, hcop⟩, hk⟩
      exact ⟨hp, q, a, hq1, hq2, ha, hcop, k, hk⟩
  rw [hsets]
  exact measurableSet_Ico.inter (MeasurableSet.iUnion (fun q =>
    MeasurableSet.iUnion (fun a => MeasurableSet.iUnion (fun k => hcell q a k))))

/-- Final unconditional Fourier-split proof candidate, using the existing
actual integrals and prime count. No analytic estimate is invoked. -/
theorem binaryFourierSplit_native : BinaryFourierSplit := by
  intro N _ _
  have hfull : (∫ α in period, binaryIntegrand N α) = weightedCount N := by
    unfold period
    rw [integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact integral_binaryIntegrand N
  have hsub : majorArcs N ⊆ period := fun _ h => h.1
  have hint : IntegrableOn (binaryIntegrand N) period := by
    have hc : IntegrableOn (binaryIntegrand N) (Set.Icc (0 : ℝ) 1) :=
      (continuous_binaryIntegrand N).continuousOn.integrableOn_Icc
    exact hc.mono_set Set.Ico_subset_Icc_self
  unfold majorContribution minorContribution minorArcs
  rw [setIntegral_sdiff (measurableSet_majorArcs N) hint hsub, hfull]
  ring

end GoldbachConjecture.BinaryFourierNativeCandidate
