import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strict comparison of the odd logarithmic kernel at a reflected pair. -/

namespace SteklovOdd

noncomputable def sunD (x y : ℝ) : ℝ :=
  Real.log (Real.sin ((x + y) / 2) / |Real.sin ((x - y) / 2)|)

noncomputable def sunR (d x : ℝ) : ℝ := Real.pi + d - x

noncomputable def sunC (d x y : ℝ) : ℝ := sunD x y - sunD (sunR d x) y

private theorem sun_sum_pos {x y : ℝ} (hx₀ : 0 < x) (hxπ : x < Real.pi)
    (hy₀ : 0 < y) (hyπ : y < Real.pi) : 0 < Real.sin ((x + y) / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

private theorem sun_diff_pos {x y : ℝ} (hx₀ : 0 < x) (hxπ : x < Real.pi)
    (hy₀ : 0 < y) (hyπ : y < Real.pi) (hne : x ≠ y) :
    0 < |Real.sin ((x - y) / 2)| := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [show (x-y)/2 = -((y-x)/2) by ring, Real.sin_neg, abs_neg]
    exact abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  · exact abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'

theorem sunD_pos {x y : ℝ} (hx₀ : 0 < x) (hxπ : x < Real.pi)
    (hy₀ : 0 < y) (hyπ : y < Real.pi) (hne : x ≠ y) : 0 < sunD x y := by
  have hsx : 0 < Real.sin (x/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsy : 0 < Real.sin (y/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcx : 0 < Real.cos (x/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcy : 0 < Real.cos (y/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  apply Real.log_pos
  apply (lt_div_iff₀ (sun_diff_pos hx₀ hxπ hy₀ hyπ hne)).mpr
  rw [one_mul]
  rw [add_div, sub_div, Real.sin_add, Real.sin_sub, abs_lt]
  constructor <;> linarith only [mul_pos hsx hcy, mul_pos hcx hsy]

private theorem sun_prod (s t : ℝ) :
    2 * (Real.sin s * Real.sin t) = Real.cos (s-t) - Real.cos (s+t) := by
  rw [Real.cos_sub, Real.cos_add]
  ring

private theorem sun_center {d x : ℝ} (hd : 0 < d) (hdx : d < x)
    (hx : x < (Real.pi+d)/2) :
    (Real.pi+d)/2 < Real.pi ∧ (Real.pi+d)/2 < sunR d x ∧ sunR d x < Real.pi ∧
    0 < Real.sin ((Real.pi+d)/2-x) ∧ 0 < Real.cos ((Real.pi+d)/2-x) := by
  unfold sunR
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
  · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  · exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

private theorem sun_cross_lt {d x y : ℝ} (hd : 0 < d) (hdx : d < x)
    (hx : x < (Real.pi+d)/2) (hy : 0 < y) (hy' : y < (Real.pi+d)/2) :
    Real.sin ((sunR d x + y)/2) * |Real.sin ((x-y)/2)| <
      Real.sin ((x+y)/2) * Real.sin ((sunR d x-y)/2) := by
  obtain ⟨ha, hx', hxπ, hsr, hcr⟩ := sun_center hd hdx hx
  let A := (Real.pi+d)/2
  let r := A-x
  have h₁ : 0 < Real.sin ((sunR d x+y)/2) :=
    sun_sum_pos (hy.trans (hy'.trans hx')) hxπ hy (hy'.trans ha)
  have h₂ : Real.cos A < Real.cos y := Real.cos_lt_cos_of_nonneg_of_le_pi hy.le ha.le hy'
  have h₃ : Real.cos A < 0 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi Real.pi_div_two_pos.le ha.le
      (show Real.pi/2 < (Real.pi+d)/2 by linarith)
    rwa [Real.cos_pi_div_two] at h
  have h₄ : Real.cos A < Real.cos y * Real.cos r :=
    (show Real.cos A ≤ Real.cos A * Real.cos r by
      simpa only [mul_one] using mul_le_mul_of_nonpos_left (Real.cos_le_one r) h₃.le).trans_lt
      (mul_lt_mul_of_pos_right h₂ hcr)
  have h₅ : 0 < Real.sin y * Real.sin r :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi hy (hy'.trans ha)) hsr
  have he : Real.sin ((sunR d x+y)/2) * |Real.sin ((x-y)/2)| =
      |Real.sin ((sunR d x+y)/2) * Real.sin ((x-y)/2)| := by
    rw [abs_mul, abs_of_pos h₁]
  rw [he, abs_lt]
  have hL := sun_prod ((sunR d x+y)/2) ((x-y)/2)
  have hR := sun_prod ((x+y)/2) ((sunR d x-y)/2)
  rw [show (sunR d x+y)/2 - (x-y)/2 = y+r by unfold r A sunR; ring,
    show (sunR d x+y)/2 + (x-y)/2 = A by unfold A sunR; ring, Real.cos_add] at hL
  rw [show (x+y)/2 - (sunR d x-y)/2 = y-r by unfold r A sunR; ring,
    show (x+y)/2 + (sunR d x-y)/2 = A by unfold A sunR; ring, Real.cos_sub] at hR
  constructor <;> linarith only [hL, hR, h₄, h₅]

theorem sunC_pos {d x y : ℝ} (hd : 0 < d) (hdx : d < x)
    (hx : x < (Real.pi+d)/2) (hy : 0 < y) (hy' : y < (Real.pi+d)/2)
    (hne : x ≠ y) : 0 < sunC d x y := by
  obtain ⟨ha, hx', hxπ, _, _⟩ := sun_center hd hdx hx
  have h₁ := sun_sum_pos (hy.trans (hy'.trans hx')) hxπ hy (hy'.trans ha)
  have h₂ : 0 < Real.sin ((sunR d x-y)/2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h₃ := sun_diff_pos (hd.trans hdx) (hx.trans ha) hy (hy'.trans ha) hne
  unfold sunC sunD
  rw [sub_pos, abs_of_pos h₂]
  exact Real.log_lt_log (div_pos h₁ h₂) ((div_lt_div_iff₀ h₂ h₃).mpr
    (sun_cross_lt hd hdx hx hy hy'))

private theorem sun_pair_lt {d x : ℝ} (hd : 0 < d) (hdx : d < x)
    (hx : x < (Real.pi+d)/2) (y : ℝ) :
    Real.sin ((sunR d x+y)/2) * Real.sin ((sunR d x+sunR d y)/2) <
      Real.sin ((x+y)/2) * Real.sin ((x+sunR d y)/2) := by
  obtain ⟨ha, _, _, hsr, _⟩ := sun_center hd hdx hx
  let A := (Real.pi+d)/2
  let r := A-x
  have hp : 0 < Real.sin d * Real.sin r :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi hd (by linarith)) hsr
  have hh (u : ℝ) : 2 * (Real.sin ((u+y)/2) * Real.sin ((u+sunR d y)/2)) =
      Real.cos (y-A) - Real.cos (u+A) := by
    rw [sun_prod, show (u+y)/2 - (u+sunR d y)/2 = y-A by unfold A sunR; ring,
      show (u+y)/2 + (u+sunR d y)/2 = u+A by unfold A sunR; ring]
  have hL := hh (sunR d x)
  have hR := hh x
  rw [show sunR d x + A = (d+r)+Real.pi by unfold r A sunR; ring,
    Real.cos_add_pi, Real.cos_add] at hL
  rw [show x + A = (d-r)+Real.pi by unfold r A; ring,
    Real.cos_add_pi, Real.cos_sub d r] at hR
  linarith only [hL, hR, hp]

theorem sunC_pair_pos {d x y : ℝ} (hd : 0 < d) (hdx : d < x)
    (hx : x < (Real.pi+d)/2) (hdy : d < y) (hy' : y < (Real.pi+d)/2)
    (hne : x ≠ y) : 0 < sunC d x y + sunC d x (sunR d y) := by
  obtain ⟨ha, hx', hxπ, _, _⟩ := sun_center hd hdx hx
  obtain ⟨_, hyR, hyπ, _, _⟩ := sun_center hd hdy hy'
  have hx₀ := hd.trans hdx
  have hy₀ := hd.trans hdy
  have hxR₀ := hx₀.trans (hx.trans hx')
  have hyR₀ := hy₀.trans (hy'.trans hyR)
  have h₁ := sun_sum_pos hx₀ (hx.trans ha) hy₀ (hy'.trans ha)
  have h₂ := sun_sum_pos hx₀ (hx.trans ha) hyR₀ hyπ
  have h₃ := sun_sum_pos hxR₀ hxπ hy₀ (hy'.trans ha)
  have h₄ := sun_sum_pos hxR₀ hxπ hyR₀ hyπ
  have hxy := sun_diff_pos hx₀ (hx.trans ha) hy₀ (hy'.trans ha) hne
  have hxRy := sun_diff_pos hxR₀ hxπ hy₀ (hy'.trans ha) (hy'.trans hx').ne'
  have hprod := Real.log_lt_log (mul_pos h₃ h₄) (sun_pair_lt hd hdx hx y)
  rw [Real.log_mul h₃.ne' h₄.ne', Real.log_mul h₁.ne' h₂.ne'] at hprod
  have he₁ : |Real.sin ((sunR d x-sunR d y)/2)| = |Real.sin ((x-y)/2)| := by
    rw [show (sunR d x-sunR d y)/2 = -((x-y)/2) by unfold sunR; ring, Real.sin_neg, abs_neg]
  have he₂ : |Real.sin ((x-sunR d y)/2)| = |Real.sin ((sunR d x-y)/2)| := by
    rw [show (x-sunR d y)/2 = -((sunR d x-y)/2) by unfold sunR; ring, Real.sin_neg, abs_neg]
  unfold sunC sunD
  rw [he₁, he₂, Real.log_div h₁.ne' hxy.ne', Real.log_div h₂.ne' hxRy.ne',
    Real.log_div h₃.ne' hxRy.ne', Real.log_div h₄.ne' hxy.ne']
  linarith only [hprod]

#print axioms sunD_pos
#print axioms sunC_pos
#print axioms sunC_pair_pos

end SteklovOdd
