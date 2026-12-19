import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHLogAverage

/-!
# A single compact test for each logarithmic average

All anchors in a finite block use the same support radius. The trace
integral and the principal multiplicity sum both evaluate the resulting
test as the logarithmic average of the individual scaled statistics.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open MeasureTheory LanglandsAssembly LanglandsAssembly.PLSIAxiomatic

def blockTest (n N : ℕ) : TestFunction :=
  (Real.log n)⁻¹ • ∑ j ∈ Finset.Icc 1 n, (oddAnchor j / (j : ℝ)) • oddTest j N

theorem blockTest_apply (n N : ℕ) (t : ℝ) :
    blockTest n N t = (Real.log n)⁻¹ *
      ∑ j ∈ Finset.Icc 1 n, (oddAnchor j / (j : ℝ)) * oddTest j N t := by
  simp only [blockTest, CompactlySupportedContinuousMap.smul_apply,
    CompactlySupportedContinuousMap.sum_apply, smul_eq_mul]

private theorem block_weights (n : ℕ) (f : ℕ → ℝ) :
    (Real.log n)⁻¹ * (∑ j ∈ Finset.Icc 1 n, (oddAnchor j / (j : ℝ)) * f j) =
      logAverage (fun j => oddAnchor j * f j) n := by
  unfold logAverage OZDIAsym.LogarithmicDensity.mean
  rw [mul_comm (Real.log n)⁻¹, ← div_eq_mul_inv]
  simp only [div_mul_eq_mul_div₀]

theorem blockTest_nonneg (n N : ℕ) (t : ℝ) : 0 ≤ blockTest n N t := by
  rw [blockTest_apply, block_weights n (fun j => oddTest j N t)]
  exact OZDIAsym.LogarithmicDensity.mean_nonneg
    (f := fun j => oddAnchor j * oddTest j N t)
    (fun j => mul_nonneg (oddAnchor_pos j).le (oddTest_bounds j N t).1) n

theorem blockTest_integral {D : PoissonLelong.Datum}
    (dec : ∀ j, ResolventDecomposition D (oddAnchor j)) (n N : ℕ) :
    (∫ t : ℝ, blockTest n N t ∂(criticalTraceMeasure D)) =
      logAverage (fun j => oddAnchor j * testIntegral D j N) n := by
  have hi (j : ℕ) : Integrable (fun t => oddTest j N t) (criticalTraceMeasure D) := by
    refine (dec j).critical_integrable.mono' (oddTest j N).continuous.aestronglyMeasurable ?_
    exact ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (oddTest_bounds j N t).1]
      exact (oddTest_bounds j N t).2
  simp only [blockTest_apply]
  rw [integral_const_mul, integral_finsetSum (Finset.Icc 1 n)
    (μ := criticalTraceMeasure D) (f := fun j t => (oddAnchor j / (j : ℝ)) * oddTest j N t)
    (fun j _ => (hi j).const_mul _)]
  simp only [integral_const_mul]
  exact block_weights n (fun j => testIntegral D j N)

private theorem block_weighted_tsum (m : ℝ → ℝ) (n N : ℕ)
    (hs : ∀ j, Summable (fun t => m t * oddTest j N t)) :
    (∑' t, m t * blockTest n N t) =
      logAverage (fun j => oddAnchor j * (∑' t, m t * oddTest j N t)) n := by
  let g : ℕ → ℝ → ℝ := fun j t => (oddAnchor j / (j : ℝ)) * (m t * oddTest j N t)
  have he (t : ℝ) : m t * blockTest n N t =
      (Real.log n)⁻¹ * ∑ j ∈ Finset.Icc 1 n, g j t := by
    rw [blockTest_apply, mul_left_comm (m t)]
    apply congrArg ((Real.log n)⁻¹ * ·)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm (m t) _ _
  have hg : ∀ j ∈ Finset.Icc 1 n, Summable (g j) :=
    fun j _ => (hs j).mul_left (oddAnchor j / (j : ℝ))
  simp_rw [he]
  rw [tsum_mul_left, Summable.tsum_finsetSum hg]
  simp only [g, tsum_mul_left]
  exact block_weights n (fun j => ∑' t, m t * oddTest j N t)

theorem principal_block_statistic (n N : ℕ) :
    principalMomentPNT.zeroStatistic (blockTest n N) =
      logAverage (fun j => oddAnchor j * principalMomentPNT.zeroStatistic (oddTest j N)) n := by
  let χ := (1 : DirichletCharacter ℂ 1)
  exact block_weighted_tsum (fun t => (AHVR.PrimeReconstruction.multiplicity χ t : ℝ))
    n N (fun j => AHVR.PrimeReconstruction.zeroStatistic_summable χ (oddTest j N))

#print axioms blockTest
#print axioms blockTest_apply
#print axioms blockTest_nonneg
#print axioms blockTest_integral
#print axioms principal_block_statistic

end Secondgen.Admission.OddURH

end
