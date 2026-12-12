import KTheta6N.Spine.KTArchSetup
import KTheta6N.Spine.KTArchStirling

section CompactScale

open Real Finset

namespace KTheta.Stage3.Arch

/-- A concrete Stirling upper bound for the actual compact scalar.
The negative quadratic logarithm will cancel the Vandermonde scaling. -/
theorem log_scale_le (n : ℕ) (hn : 0 < n) :
    Real.log (Family.scale n : ℝ) ≤
      -36 * (n:ℝ)^2 * Real.log (8*(n:ℝ)) +
      64 * scaleConstant * (n:ℝ)^2 +
      30 * (n:ℝ) * Real.log (8*(n:ℝ)) + 36 * (n:ℝ) := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hset : Ico 1 (6*n) = Icc 1 (6*n-1) := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hS : (Family.scale n : ℝ) =
      ((8*n).factorial : ℝ)^(12*n) * 4^(6*n-1) /
        (((n.factorial : ℝ)^(60*n)) *
          ∏ i ∈ Icc 1 (6*n-1), ((2*i).factorial : ℝ)^2) := by
    simp only [Family.scale]
    push_cast
    rw [hset]
  have hprod : (0:ℝ) < ∏ i ∈ Icc 1 (6*n-1), ((2*i).factorial : ℝ)^2 :=
    Finset.prod_pos fun i _ => by positivity
  rw [hS, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_prod (fun i _ => by positivity)]
  simp only [Real.log_pow, ← Finset.mul_sum]
  have h1 := log_factorial_le (m := 8*n) (by omega)
  have h2 := log_factorial_ge n
  have h3 := sum_log_factorial_two_mul_ge (h := 6*n) (by omega)
  have hN : Real.log (n:ℝ) = Real.log (8*(n:ℝ)) - Real.log 8 := by
    rw [Real.log_mul (by norm_num) hnR.ne']
    ring
  have h12 : Real.log (2*(6*(n:ℝ))) =
      Real.log (3/2) + Real.log (8*(n:ℝ)) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    ring
  have hlog4 : Real.log (4:ℝ) ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h ⊢
    linarith
  have hlog32 : Real.log (3/2 : ℝ) ≤ 1/2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/2)
    norm_num at h ⊢
    exact h
  have hh1 : ((6*n-1 : ℕ):ℝ) = 6*(n:ℝ)-1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hh1]
  push_cast at h1 h2 h3 ⊢
  rw [hN] at h2
  rw [h12] at h3
  unfold scaleConstant
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hA : 0 ≤ 6*(n:ℝ)-1 := by linarith
  have hB : 0 ≤ 24*(n:ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 12*(n:ℝ)),
    mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 60*(n:ℝ)),
    mul_le_mul_of_nonneg_left hlog4 hA,
    mul_le_mul_of_nonneg_left hlog32 hB]

end KTheta.Stage3.Arch

end CompactScale
