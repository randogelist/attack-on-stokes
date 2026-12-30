import CollatzDeltaOne.Positive.TowardOne.Fan
import CollatzDeltaOne.Positive.TowardOne.Short

/-!
Bound the half-chord at the four thresholds of the packing estimate.
The cubic sine bound at half the angle suffices at all four thresholds.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.TowardOne.Fan
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open CollatzDeltaOne.Positive.TowardOne.Window
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem cos_cut {x y s c : ℝ} (hx : 0 ≤ x/20000) (hy : x/20000 ≤ y)
    (hs : 0 ≤ s) (hl : s ≤ x/20000 - y^3/6) (hu : 1 - 2*s^2 ≤ c) :
    Real.cos (x/10000) ≤ c := by
  have ht : s ≤ Real.sin (x/20000) := by
    refine le_trans ?_ (Real.sin_ge_sub_cube hx)
    linarith only [hl, pow_le_pow_left₀ hx hy 3]
  rw [show x/10000 = 2*(x/20000) by ring, Real.cos_two_mul_eq_one_sub]
  linarith only [hu, pow_le_pow_left₀ hs ht 2]

private theorem local_weight {h : ℕ} (b : ℤ)
    (hc : 2*|b| ≤ (3:ℤ)^(h+1)) :
    damp (h := h) (b : Res h) 1 ≤ weight ((3:ℤ)^(h+1)) b := by
  let D := (3:ℕ)^(h+1)
  have hc' : 2*|b| ≤ (D:ℤ) := by simpa [D] using hc
  have bound (m : ℤ) (hm : 0 ≤ (m : ℝ)) (hu : (m:ℝ) ≤ 5000)
      (hl : m*(3:ℤ)^(h+1) ≤ 10000*|b|) :
      damp (h := h) (b : Res h) 1 ≤ Real.cos ((m:ℝ)*π/10000) := by
    have hh : (m:ℝ)*(D:ℝ) ≤ 10000*|(b:ℝ)| := by
      exact_mod_cast (show m*(D:ℤ) ≤ 10000*|b| by simpa [D] using hl)
    have hn := centered_norm b hc' (x := (m:ℝ)*π/10000) (by positivity)
      (by linarith only [mul_le_mul_of_nonneg_right hu Real.pi_pos.le])
      (by linarith only [mul_le_mul_of_nonneg_left hh Real.pi_pos.le])
    rw [damp, if_pos rfl]
    linarith only [hn]
  unfold weight
  split_ifs with h1 h2 h3 h4
  · exact damp_le_one _ _
  · refine (bound 1249 (by norm_num) (by norm_num) (le_of_not_gt h1)).trans ?_
    push_cast
    exact cos_cut (y := 1962/10000) (s := 1949/10000) (by positivity)
      (by linarith only [Real.pi_lt_d4]) (by norm_num)
      (by linarith only [Real.pi_gt_d6]) (by norm_num)
  · refine (bound 2498 (by norm_num) (by norm_num) (le_of_not_gt h2)).trans ?_
    push_cast
    exact cos_cut (y := 3924/10000) (s := 3823/10000) (by positivity)
      (by linarith only [Real.pi_lt_d4]) (by norm_num)
      (by linarith only [Real.pi_gt_d6]) (by norm_num)
  · refine (bound 3747 (by norm_num) (by norm_num) (le_of_not_gt h3)).trans ?_
    push_cast
    exact cos_cut (y := 5886/10000) (s := 5545/10000) (by positivity)
      (by linarith only [Real.pi_lt_d4]) (by norm_num)
      (by linarith only [Real.pi_gt_d6]) (by norm_num)
  · refine (bound 4996 (by norm_num) (by norm_num) (le_of_not_gt h4)).trans ?_
    push_cast
    exact cos_cut (y := 7848/10000) (s := 7042/10000) (by positivity)
      (by linarith only [Real.pi_lt_d4]) (by norm_num)
      (by linarith only [Real.pi_gt_d6]) (by norm_num)

private theorem scale_weight {x y d : ℤ} (hy : 0 < y) :
    weight (y*d) (y*x) = weight d x := by
  unfold weight
  rw [abs_mul, abs_of_pos hy, mul_left_comm (10000:ℤ), mul_left_comm (1249:ℤ),
    mul_left_comm (2498:ℤ), mul_left_comm (3747:ℤ), mul_left_comm (4996:ℤ)]
  simp only [mul_lt_mul_iff_right₀ hy]

theorem damp_weight {i h j : ℕ} (z : Res h) (hij : i+j=h) (t : ℕ)
    {n : ℕ} (w : Word (2*n)) (k : ℕ) :
    damp (phaseAt h z t j w k) (pc w k) ≤
      if pc w k = 1 then weight ((3:ℤ)^(i+1)) (red z t j (pc w) k) else 1 := by
  by_cases hk : pc w k = 1
  · rw [if_pos hk, hk]
    have hx := local_weight (phaseLift z t j (pc w) k) (phaseLift_centered z t j (pc w) k)
    rw [phaseLift_cast, ← red_mul z (show j ≤ h by omega),
      show (3:ℤ)^(h+1) = 3^j * 3^(i+1) by rw [← pow_add, show j+(i+1)=h+1 by omega],
      scale_weight (by positivity)] at hx
    simpa only [pairPhase, sum_pc, phaseAt] using hx
  · rw [if_neg hk]
    exact damp_le_one _ _

end CollatzDeltaOne.Positive.TowardOne.Fan
end
