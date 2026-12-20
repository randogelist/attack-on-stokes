import Mathlib

/-!
The multiplier vanishes at both imaginary endpoints of the disc. To bound
its ratio on the circle, the two terms in
  (1 + b) (1 + w) = (1 + b w) + (w + b)
have equal norm when b is real and w is on the unit circle.
-/

noncomputable section
namespace RHRedPrimeRootDisc

open scoped ComplexConjugate

private def damping (m : ℕ) : ℝ := 1 - 1 / (4 * (m : ℝ))

def multiplier (m : ℕ) (R : ℝ) (z : ℂ) : ℂ :=
  let w := (z / (R : ℂ)) ^ 2
  (1 + w) * ((1 + w) / (1 + (damping m : ℂ) * w)) ^ m

theorem multiplier_zero {m : ℕ} (hm : 0 < m) {R : ℝ} (hR : 0 < R) :
    multiplier m R 0 = 1 := by
  simp [multiplier]

private theorem damping_nonneg {m : ℕ} (hm : 0 < m) : 0 ≤ damping m := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  rw [damping, sub_nonneg, div_le_one (by positivity)]
  linarith

private theorem damping_bound {m : ℕ} (hm : 0 < m) :
    (7 / 8 : ℝ) ≤ ((1 + damping m) / 2) ^ m := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  calc
    _ = 1 + (m : ℝ) * ((1 + damping m) / 2 - 1) := by
      unfold damping
      field_simp <;> ring
    _ ≤ _ := one_add_mul_sub_le_pow (by linarith only [damping_nonneg hm]) m

private theorem denominator_le {m : ℕ} (hm : 0 < m) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    1 / (4 * (m : ℝ)) ≤ ‖1 + (damping m : ℂ) * w‖ := by
  have hb := damping_nonneg hm
  have h := norm_sub_norm_le (1 : ℂ) (-((damping m : ℂ) * w))
  rw [norm_one, norm_neg, norm_mul, Complex.norm_of_nonneg hb, sub_neg_eq_add] at h
  have ht := mul_le_of_le_one_right hb hw
  have he : 1 - damping m = 1 / (4 * (m : ℝ)) := by rw [damping, sub_sub_cancel]
  linarith only [h, ht, he]

theorem multiplier_diff {m : ℕ} (hm : 0 < m) {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : ‖z‖ ≤ R) : DifferentiableAt ℂ (multiplier m R) z := by
  have hw : ‖(z / (R : ℂ)) ^ 2‖ ≤ 1 := by
    rw [norm_pow, norm_div, Complex.norm_of_nonneg hR.le]
    exact pow_le_one₀ (div_nonneg (norm_nonneg _) hR.le) ((div_le_one hR).mpr hz)
  have hd : 1 + (damping m : ℂ) * (z / (R : ℂ)) ^ 2 ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (denominator_le hm hw))
  have hu : DifferentiableAt ℂ (fun v : ℂ => (v / (R : ℂ)) ^ 2) z :=
    ((differentiableAt_id : DifferentiableAt ℂ (id : ℂ → ℂ) z).div_const (R : ℂ)).pow 2
  have hn := hu.const_add (1 : ℂ)
  have he := (hu.const_mul (damping m : ℂ)).const_add (1 : ℂ)
  exact hn.mul ((hn.div he hd).pow m)

private theorem unit_mul_conj {w : ℂ} (hw : ‖w‖ = 1) : w * conj w = 1 := by
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw, one_pow, Complex.ofReal_one]

private theorem circle_numerator {u : ℂ} (hu : ‖u‖ = 1) :
    ‖1 + u ^ 2‖ = 2 * |u.re| := by
  have he : 1 + u ^ 2 = u * (u + conj u) := by
    rw [mul_add, unit_mul_conj hu, pow_two, add_comm]
  rw [he, norm_mul, hu, one_mul, Complex.add_conj, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem circle_ratio {w : ℂ} (hw : ‖w‖ = 1) (b : ℝ) (hb : 0 ≤ b) :
    ((1 + b) / 2) * ‖1 + w‖ ≤ ‖1 + (b : ℂ) * w‖ := by
  have he : w * conj (1 + (b : ℂ) * w) = w + (b : ℂ) := by
    rw [map_add, map_one, map_mul, Complex.conj_ofReal, mul_add, mul_one,
      mul_left_comm w (b : ℂ), unit_mul_conj hw, mul_one]
  have he' : ‖w + (b : ℂ)‖ = ‖1 + (b : ℂ) * w‖ := by
    rw [← he, norm_mul, hw, one_mul, Complex.norm_conj]
  have hid : ((1 + b : ℝ) : ℂ) * (1 + w) = (1 + (b : ℂ) * w) + (w + (b : ℂ)) := by
    rw [Complex.ofReal_add, Complex.ofReal_one]
    ring
  have h := norm_add_le (1 + (b : ℂ) * w) (w + (b : ℂ))
  rw [← hid, norm_mul, Complex.norm_of_nonneg (add_nonneg zero_le_one hb), he'] at h
  linarith only [h]

private theorem ratio_power {m : ℕ} (hm : 0 < m) {w : ℂ} (hw : ‖w‖ = 1) :
    (‖1 + w‖ / ‖1 + (damping m : ℂ) * w‖) ^ m ≤ (8 / 7 : ℝ) := by
  have hb := damping_nonneg hm
  have hd : 0 < ‖1 + (damping m : ℂ) * w‖ :=
    lt_of_lt_of_le (by positivity) (denominator_le hm hw.le)
  let r := ‖1 + w‖ / ‖1 + (damping m : ℂ) * w‖
  have hr : 0 ≤ r := div_nonneg (norm_nonneg _) hd.le
  have h : ((1 + damping m) / 2) * r ≤ 1 := by
    unfold r
    rw [← mul_div_assoc, div_le_one hd]
    exact circle_ratio hw _ hb
  have hp := pow_le_pow_left₀ (mul_nonneg (by positivity) hr) h m
  rw [mul_pow, one_pow] at hp
  have hfinal := (mul_le_mul_of_nonneg_right (damping_bound hm) (pow_nonneg hr m)).trans hp
  change r ^ m ≤ 8 / 7
  linarith only [hfinal]

/-- The linear estimate is uniform in m. The second estimate gains a
power at each iteration and has explicit constant 2 (8m)^m. -/
theorem multiplier_bounds (m : ℕ) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R → ∀ (z : ℂ), ‖z‖ = R →
      ‖multiplier m R z‖ ≤ 16 / 7 * (|z.re| / R) ∧
      ‖multiplier m R z‖ ≤ C * (|z.re| / R) ^ (m + 1) := by
  refine ⟨2 * (8 * (m : ℝ)) ^ m, by positivity, ?_⟩
  intro R hR z hz
  let u := z / (R : ℂ)
  let w := u ^ 2
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_div, hz, Complex.norm_of_nonneg hR.le, div_self hR.ne']
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_pow, hu, one_pow]
  have hn : ‖1 + w‖ = 2 * (|z.re| / R) := by
    unfold w
    rw [circle_numerator hu]
    unfold u
    rw [Complex.div_ofReal_re, abs_div, abs_of_pos hR]
  have he : ‖multiplier m R z‖ =
      ‖1 + w‖ * (‖1 + w‖ / ‖1 + (damping m : ℂ) * w‖) ^ m := by
    change ‖(1 + w) * ((1 + w) / (1 + (damping m : ℂ) * w)) ^ m‖ = _
    rw [norm_mul, norm_pow, norm_div]
  rw [he]
  constructor
  · refine (mul_le_mul_of_nonneg_left (ratio_power hm hw) (norm_nonneg _)).trans ?_
    rw [hn]
    exact le_of_eq (by ring)
  · have hd : 0 < 1 / (4 * (m : ℝ)) := by positivity
    have hr := div_le_div_of_nonneg_left (norm_nonneg (1 + w)) hd (denominator_le hm hw.le)
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (norm_nonneg _)) hr m)
      (norm_nonneg (1 + w))).trans ?_
    rw [hn, div_div_eq_mul_div, div_one,
      show 2 * (|z.re| / R) * (4 * (m : ℝ)) = 8 * (m : ℝ) * (|z.re| / R) by ring,
      mul_pow, pow_succ]
    exact le_of_eq (by ring)

end RHRedPrimeRootDisc
