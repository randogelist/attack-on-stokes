import CollatzDeltaOne.Positive.TowardOne.Fan
import CollatzDeltaOne.Positive.TowardOne.Short

/-! The exact cosine at the centered angle bounds the local damping.
Cancel the common factor before grouping successors by reduced phase. -/
noncomputable section
namespace CollatzDeltaOne.Positive.TowardOne.Fan
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open CollatzDeltaOne.Positive.TowardOne.Window
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem local_weight {h : ℕ} (b : ℤ)
    (hc : 2*|b| ≤ (3:ℤ)^(h+1)) :
    damp (h := h) (b : Res h) 1 ≤ weight ((3:ℤ)^(h+1)) b := by
  let D := (3:ℕ)^(h+1)
  have hd : 0 < (D:ℝ) := by unfold D; positivity
  have hc' : 2*|b| ≤ (D:ℤ) := by simpa [D] using hc
  have hb : 2*|(b:ℝ)| ≤ (D:ℝ) := by exact_mod_cast hc'
  have hn := centered_norm b hc' (x := π * |(b:ℝ)| / (D:ℝ)) (by positivity)
    (by
      rw [div_le_iff₀ hd]
      linarith only [mul_le_mul_of_nonneg_left hb Real.pi_pos.le])
    (by rw [div_mul_cancel₀ _ hd.ne'])
  have he : |π * (b:ℝ) / (D:ℝ)| = π * |(b:ℝ)| / (D:ℝ) := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hd]
  rw [← he, Real.cos_abs] at hn
  have he' : ((↑((3:ℤ)^(h+1))):ℝ) = (D:ℝ) := by simp [D]
  rw [damp, if_pos rfl, weight, he']
  refine le_trans ?_ (le_max_right _ _)
  linarith only [hn]

private theorem scale_weight {x y d : ℤ} (hy : 0 < y) :
    weight (y*d) (y*x) = weight d x := by
  have hy' : 0 < (y:ℝ) := by exact_mod_cast hy
  unfold weight
  push_cast
  rw [mul_left_comm π (y:ℝ) (x:ℝ), mul_div_mul_left _ _ hy'.ne']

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
