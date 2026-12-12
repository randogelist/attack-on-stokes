import Mathlib

/-! A one-step estimate for the weighted logarithm of an integer distance. -/
noncomputable section
namespace UniformOddZeta.Distance

def primitive (N x : ℝ) : ℝ :=
  (N*x - x^2/2) * Real.log x - N*x + x^2/4

theorem primitive_step (N x : ℝ) (hx : 1 ≤ x) (hN : x+1 ≤ N) :
    -(Real.log N)/2 - 1/4 ≤ primitive N (x+1) - primitive N x - (N-x)*Real.log x ∧
    primitive N (x+1) - primitive N x - (N-x)*Real.log x ≤
      2*N*(Real.log (x+1) - Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  let δ := Real.log (x+1) - Real.log x
  have hlo : 0 ≤ (x+1)*δ - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hx0 hx1)
    rw [Real.log_div hx0.ne' hx1.ne'] at h
    have ht := (le_div_iff₀ hx1).mp (show Real.log x - Real.log (x+1) + 1 ≤ x/(x+1)
      by linarith only [h])
    unfold δ
    linarith only [ht]
  have hhi : (x+1)*δ - 1 ≤ δ := by
    have h := Real.log_le_sub_one_of_pos (div_pos hx1 hx0)
    rw [Real.log_div hx1.ne' hx0.ne'] at h
    have ht := (le_div_iff₀ hx0).mp (show Real.log (x+1) - Real.log x + 1 ≤ (x+1)/x
      by linarith only [h])
    unfold δ
    linarith only [ht]
  have he : primitive N (x+1) - primitive N x - (N-x)*Real.log x =
      -(Real.log x)/2 - 1/4 + (N - (x+1)/2) * ((x+1)*δ - 1) := by
    unfold primitive δ
    ring
  rw [he]
  constructor
  · have hlog := Real.log_le_log hx0 (show x ≤ N by linarith)
    have hpos := mul_nonneg (show 0 ≤ N - (x+1)/2 by linarith) hlo
    linarith only [hlog, hpos]
  · have hmul := mul_le_mul (show N - (x+1)/2 ≤ 2*N by linarith) hhi hlo
      (show 0 ≤ 2*N by linarith)
    change _ ≤ 2*N*δ
    linarith only [hmul, Real.log_nonneg hx]

end UniformOddZeta.Distance
