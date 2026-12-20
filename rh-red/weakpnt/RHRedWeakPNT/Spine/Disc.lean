import RHRedWeakPNT.Spine.Jet

/-! A zero-free disc about each point of the truncated Perron segment.
The Euler product gives a lower bound a little to the right of the segment.
Cauchy's estimate controls the loss on returning to the disc. -/

namespace RHRedWeakPNT

private theorem product_lower {a b c R : ℝ} (hR : 0 < R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hap : a ≤ R ^ 17) (hcs : c ≤ R) (h : 1 ≤ a ^ 3 * b ^ 4 * c) :
    1 ≤ R ^ 13 * b := by
  have h4 : 1 ≤ (R ^ 13 * b) ^ 4 := by
    calc
      1 ≤ a ^ 3 * b ^ 4 * c := h
      _ ≤ (R ^ 17) ^ 3 * b ^ 4 * R :=
        mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hap 3)
          (by positivity)) hcs hc (by positivity)
      _ = (R ^ 13 * b) ^ 4 := by ring
  apply (sq_le_sq₀ zero_le_one (by positivity : 0 ≤ R ^ 13 * b)).mp
  apply (sq_le_sq₀ (sq_nonneg _) (sq_nonneg _)).mp
  rw [one_pow, one_pow, ← pow_mul]
  exact h4

private theorem moved_lower {a b R : ℝ} (hR : 4 ≤ R)
    (ha : 1 ≤ R ^ 13 * a) (hb : a ≤ b + R ^ 2 * (2 * (R ^ 16)⁻¹)) :
    1 ≤ R ^ 14 * b := by
  have hR0 : 0 < R := by linarith
  have h : R ≤ R ^ 14 * b + 2 := by
    calc
      R ≤ R * (R ^ 13 * a) := le_mul_of_one_le_right hR0.le ha
      _ = R ^ 14 * a := by ring
      _ ≤ R ^ 14 * (b + R ^ 2 * (2 * (R ^ 16)⁻¹)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = R ^ 14 * b + 2 * (R ^ 16 * (R ^ 16)⁻¹) := by ring
      _ = R ^ 14 * b + 2 := by rw [mul_inv_cancel₀ (by positivity), mul_one]
  linarith only [h, hR]

theorem disc {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 ≠ 1)
    (x T R : ℝ) (hx : 1 < x) (hT : 1 ≤ T) (hR : 4 ≤ R) (hL : R ^ 16 ≤ Real.log x)
    (hP : ‖DirichletCharacter.LFunctionTrivChar q (1 + (((R ^ 16)⁻¹ : ℝ) : ℂ))‖ ≤ R ^ 17)
    (hS : ∀ ξ : DirichletCharacter ℂ q, ξ ≠ 1 → ∀ s : ℂ, |s.re - 1| ≤ 4 / R →
      |s.im| ≤ 2 * T + 2 → ‖ξ.LFunction s‖ ≤ R) :
    ∀ t ∈ Set.Icc (-T) T, ∀ w ∈ Metric.closedBall (line x t) ((R ^ 16)⁻¹),
      χ.LFunction w ≠ 0 ∧ ‖amp χ w‖ ≤ R ^ 17 / ‖line x t‖ := by
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  let δ : ℝ := (R ^ 16)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (pow_pos hR0 16)
  have hδr : δ ≤ 1 / R := by
    rw [one_div]
    apply (inv_le_inv₀ (pow_pos hR0 16) hR0).mpr
    simpa only [pow_one] using (pow_le_pow_right₀ hR1 (show 1 ≤ 16 by decide))
  have hr : 1 / R ≤ 1 / 4 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) hR
  have hlx : 0 < 1 / Real.log x := one_div_pos.mpr (Real.log_pos hx)
  have hld : 1 / Real.log x ≤ δ := by
    rw [one_div]
    exact (inv_le_inv₀ (Real.log_pos hx) (pow_pos hR0 16)).mpr hL
  have hχ1 : χ ≠ 1 := fun h => hχ (by rw [h, one_pow])
  have hdiff := DirichletCharacter.differentiable_LFunction hχ1
  intro t ht
  let s₀ : ℂ := 1 + (δ : ℂ) + Complex.I * (t : ℂ)
  let s₂ : ℂ := 1 + (δ : ℂ) + 2 * Complex.I * (t : ℂ)
  have hs₀re : s₀.re = 1 + δ := by simp [s₀, Complex.mul_re]
  have hs₀im : s₀.im = t := by simp [s₀, Complex.mul_im]
  have hs₂re : s₂.re = 1 + δ := by simp [s₂, Complex.mul_re, Complex.mul_im]
  have hs₂im : s₂.im = 2 * t := by simp [s₂, Complex.mul_re, Complex.mul_im]
  have h2 : ‖(χ ^ 2 : DirichletCharacter ℂ q).LFunction s₂‖ ≤ R := by
    apply hS _ hχ
    · rw [hs₂re, show 4 / R = 4 * (1 / R) by ring, abs_le]
      constructor <;> linarith only [hδ, hδr]
    · rw [hs₂im, abs_le]
      constructor <;> linarith only [ht.1, ht.2]
  have hbase : 1 ≤ R ^ 13 * ‖χ.LFunction s₀‖ := by
    have hp := χ.norm_LFunction_product_ge_one hδ t
    rw [norm_mul, norm_mul, norm_pow, norm_pow] at hp
    exact product_lower hR0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hP h2 hp
  have near : dist (line x t) s₀ ≤ δ := by
    have he : line x t - s₀ = ((1 / Real.log x - δ : ℝ) : ℂ) := by
      unfold line s₀
      push_cast
      ring
    rw [dist_eq_norm, he, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [hlx, hld, hδ]
  have inStrip (v : ℂ) (hv : dist v s₀ ≤ 1 / R + 2 * δ) : ‖χ.LFunction v‖ ≤ R := by
    rw [dist_eq_norm] at hv
    have hre := abs_le.mp ((Complex.abs_re_le_norm (v - s₀)).trans hv)
    have him := abs_le.mp ((Complex.abs_im_le_norm (v - s₀)).trans hv)
    rw [Complex.sub_re, hs₀re] at hre
    rw [Complex.sub_im, hs₀im] at him
    apply hS χ hχ1
    · rw [show 4 / R = 4 * (1 / R) by ring, abs_le]
      constructor <;> linarith only [hre.1, hre.2, hδ, hδr]
    · rw [abs_le]
      constructor <;> linarith only [him.1, him.2, ht.1, ht.2, hδr, hr, hT]
  have hd (u : ℂ) (hu : u ∈ Metric.closedBall s₀ (2 * δ)) :
      ‖deriv χ.LFunction u‖ ≤ R ^ 2 := by
    have hb (v : ℂ) (hv : v ∈ Metric.sphere u (1 / R)) : ‖χ.LFunction v‖ ≤ R :=
      inStrip v ((dist_triangle v u s₀).trans
        (add_le_add (Metric.mem_sphere.mp hv).le (Metric.mem_closedBall.mp hu)))
    calc
      ‖deriv χ.LFunction u‖ ≤ R / (1 / R) :=
        Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (one_div_pos.mpr hR0)
          hdiff.diffContOnCl hb
      _ = R ^ 2 := by rw [div_div_eq_mul_div, div_one, pow_two]
  intro w hw
  have hw₀ : dist w (line x t) ≤ δ := Metric.mem_closedBall.mp hw
  have hw₁ : dist w s₀ ≤ 2 * δ := by
    rw [two_mul]
    exact (dist_triangle w (line x t) s₀).trans (add_le_add hw₀ near)
  have hw₂ : w ∈ Metric.closedBall s₀ (2 * δ) := Metric.mem_closedBall.mpr hw₁
  have hmove : ‖χ.LFunction w - χ.LFunction s₀‖ ≤ R ^ 2 * (2 * δ) := by
    have hm := (convex_closedBall s₀ (2 * δ)).norm_image_sub_le_of_norm_deriv_le
      (fun u _ => hdiff u) hd (Metric.mem_closedBall_self (by positivity)) hw₂
    rw [dist_eq_norm] at hw₁
    exact hm.trans (mul_le_mul_of_nonneg_left hw₁ (by positivity))
  have hwL : 1 ≤ R ^ 14 * ‖χ.LFunction w‖ := by
    apply moved_lower hR hbase
    calc
      ‖χ.LFunction s₀‖ = ‖χ.LFunction w - (χ.LFunction w - χ.LFunction s₀)‖ := by
        rw [sub_sub_cancel]
      _ ≤ ‖χ.LFunction w‖ + ‖χ.LFunction w - χ.LFunction s₀‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add le_rfl hmove
  have hn : χ.LFunction w ≠ 0 := by
    intro he
    rw [he, norm_zero, mul_zero] at hwL
    exact one_ne_zero (le_antisymm hwL zero_le_one)
  have hline : 1 ≤ ‖line x t‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [line, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero]
    exact le_add_of_nonneg_right hlx.le
  have hwline : ‖line x t‖ ≤ 2 * ‖w‖ := by
    have h : ‖line x t‖ ≤ ‖w‖ + δ := by
      rw [dist_eq_norm] at hw₀
      calc
        ‖line x t‖ = ‖w - (w - line x t)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖w‖ + ‖w - line x t‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add le_rfl hw₀
    linarith only [h, hline, hδr, hr]
  have hlog : ‖deriv χ.LFunction w‖ / ‖χ.LFunction w‖ ≤ R ^ 16 := by
    rw [div_le_iff₀ (norm_pos_iff.mpr hn)]
    calc
      ‖deriv χ.LFunction w‖ ≤ R ^ 2 := hd w hw₂
      _ ≤ R ^ 2 * (R ^ 14 * ‖χ.LFunction w‖) := le_mul_of_one_le_right (by positivity) hwL
      _ = _ := by ring
  have hwpos : 0 < ‖w‖ := by linarith only [hline, hwline]
  refine ⟨hn, ?_⟩
  rw [amp, norm_div, norm_neg, norm_div, div_le_div_iff₀ hwpos (zero_lt_one.trans_le hline)]
  calc
    _ ≤ R ^ 16 * (2 * ‖w‖) := mul_le_mul hlog hwline (norm_nonneg _) (by positivity)
    _ = (R ^ 16 * 2) * ‖w‖ := by rw [mul_assoc]
    _ ≤ (R ^ 16 * R) * ‖w‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hR]) (by positivity)) hwpos.le
    _ = _ := by ring

end RHRedWeakPNT
