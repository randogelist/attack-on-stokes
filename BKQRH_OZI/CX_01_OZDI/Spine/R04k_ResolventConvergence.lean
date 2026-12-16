import CX_01_OZDI.Spine.R04j_PolynomialChain
import CX_01_OZDI.Spine.S02a_Summability

noncomputable section
namespace CX01OZDI

-- Candidate proofs; no elaboration or kernel execution.
def resolventTerm (z : ℂ) (i : Index) (n : ℕ) : ℂ :=
  (((-Real.log ((n : ℝ)+1)) ^ i.2 : ℝ) : ℂ) /
    (((n : ℂ)+1) ^ (2*i.1+3) * (1-z/(((n : ℂ)+1)^2)))

theorem resolvent_denominator_bound (a : ℝ) (ha : 0 < a)
    (z : ℂ) (hz : 0 < z.im) :
    ‖(1 : ℂ) / (1-z/(a : ℂ))‖ ≤ 1 + ‖z‖ / z.im := by
  have him : ((a : ℂ) - z).im = -z.im := by simp
  have hl : z.im ≤ ‖(a : ℂ)-z‖ := by
    have h := Complex.abs_im_le_norm ((a : ℂ)-z)
    rw [him, abs_neg, abs_of_pos hz] at h
    exact h
  have hn : (a : ℂ)-z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hl
    linarith
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have he : (1 : ℂ)/(1-z/(a : ℂ)) = (a : ℂ)/((a : ℂ)-z) := by
    field_simp
    <;> ring
  rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have ht : a ≤ ‖(a : ℂ)-z‖ + ‖z‖ := by
    calc
      a = ‖(a : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      _ = ‖((a : ℂ)-z)+z‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  have hd : 0 < ‖(a : ℂ)-z‖ := lt_of_lt_of_le hz hl
  calc
    a / ‖(a : ℂ)-z‖ ≤ (‖(a : ℂ)-z‖ + ‖z‖) / ‖(a : ℂ)-z‖ := by gcongr
    _ = 1 + ‖z‖ / ‖(a : ℂ)-z‖ := by rw [add_div, div_self (ne_of_gt hd)]
    _ ≤ _ := by gcongr

theorem resolventTerm_majorant (z : ℂ) (hz : 0 < z.im) (i : Index) (n : ℕ) :
    ‖resolventTerm z i n‖ ≤
      (1 + ‖z‖ / z.im) * (i.2.factorial : ℝ) / ((n : ℝ)+1)^2 := by
  have hbase := gradient_term_majorant 1 ((n : ℝ)+1) i.1 i.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hres := resolvent_denominator_bound (((n : ℝ)+1)^2) (by positivity) z hz
  have he : resolventTerm z i n =
      (((( -Real.log ((n : ℝ)+1)) ^ i.2 : ℝ) : ℂ) / (((n : ℂ)+1)^(2*i.1+3))) *
      (1 / (1-z/(((n : ℂ)+1)^2))) := by
    unfold resolventTerm
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
    ac_rfl
  rw [he, norm_mul]
  have hb : ‖((((-Real.log ((n : ℝ)+1)) ^ i.2 : ℝ) : ℂ) / (((n : ℂ)+1)^(2*i.1+3)))‖ ≤
      (i.2.factorial : ℝ) / ((n : ℝ)+1)^2 := by simpa using hbase
  have hr : ‖(1 : ℂ)/(1-z/(((n : ℂ)+1)^2))‖ ≤ 1 + ‖z‖ / z.im := by exact_mod_cast hres
  calc
    _ ≤ ((i.2.factorial : ℝ) / ((n : ℝ)+1)^2) * (1 + ‖z‖ / z.im) :=
      mul_le_mul hb hr (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem resolventTerm_summable_norm (z : ℂ) (hz : 0 < z.im) (i : Index) :
    Summable (fun n => ‖resolventTerm z i n‖) := by
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) (resolventTerm_majorant z hz i)
  simpa [div_eq_mul_inv, mul_assoc] using
    shifted_quadratic_summable.mul_left ((1 + ‖z‖ / z.im) * (i.2.factorial : ℝ))

theorem resolventTerm_summable (z : ℂ) (hz : 0 < z.im) (i : Index) :
    Summable (resolventTerm z i) :=
  (resolventTerm_summable_norm z hz i).of_norm

end CX01OZDI
