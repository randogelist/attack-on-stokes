import OddZeta.Uniform10r3.Spine.ComplexWeight

/-! Two-sided control of the linear factors and their entire centered
product under a complex displacement of norm at most one half. -/
noncomputable section
namespace UniformOddZeta.Sampling

theorem factor_distortion (x : ℝ) (u : ℂ) (hx : 1 ≤ x) (hu : ‖u‖ ≤ 1 / 2) :
    ‖(x : ℂ) + u‖ ≤ x * Real.exp (2 * ‖u‖) ∧
      x ≤ ‖(x : ℂ) + u‖ * Real.exp (2 * ‖u‖) := by
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hxnorm : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
  have hup := norm_add_le (x : ℂ) u
  rw [hxnorm] at hup
  have hlo := norm_sub_le ((x : ℂ) + u) u
  rw [add_sub_cancel_right, hxnorm] at hlo
  have hsmall : 1 / 2 ≤ ‖(x : ℂ) + u‖ := by linarith only [hx, hu, hlo]
  have he : 1 + 2 * ‖u‖ ≤ Real.exp (2 * ‖u‖) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have aux (a : ℝ) (ha : 1 / 2 ≤ a) : a + ‖u‖ ≤ a * Real.exp (2 * ‖u‖) := by
    have ha0 : 0 ≤ a := by linarith only [ha]
    calc
      _ ≤ a * (1 + 2 * ‖u‖) := by
        linarith only [mul_le_mul_of_nonneg_right ha (norm_nonneg u)]
      _ ≤ _ := mul_le_mul_of_nonneg_left he ha0
  exact ⟨hup.trans (aux x (by linarith only [hx])), hlo.trans (aux _ hsmall)⟩

private theorem factor_norm_distortion (x : ℝ) (u : ℂ) (hx : 1 ≤ x) (hu : ‖u‖ ≤ 1 / 2) :
    ‖(x : ℂ) + u‖ ≤ ‖(x : ℂ)‖ * Real.exp (2 * ‖u‖) ∧
      ‖(x : ℂ)‖ ≤ ‖(x : ℂ) + u‖ * Real.exp (2 * ‖u‖) := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hx] : 0 ≤ x)]
  exact factor_distortion x u hx hu

private theorem combine_distortion {A B C A' B' C' : ℂ} {E : ℝ} {n : ℕ}
    (hE : 0 ≤ E) (ha : ‖A‖ ≤ ‖A'‖ * E ^ n) (hb : ‖B‖ ≤ ‖B'‖ * E)
    (hc : ‖C‖ ≤ ‖C'‖ * E) :
    ‖A * (B * C)‖ ≤ ‖A' * (B' * C')‖ * E ^ (n + 2) := by
  simp only [norm_mul]
  calc
    _ ≤ (‖A'‖ * E ^ n) * ((‖B'‖ * E) * (‖C'‖ * E)) :=
      mul_le_mul ha (mul_le_mul hb hc (norm_nonneg C) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem DC_distortion (b : ℕ) (x : ℝ) (u : ℂ)
    (hx : (b : ℝ) + 1 ≤ x) (hu : ‖u‖ ≤ 1 / 2) :
    ‖DC b ((x : ℂ) + u)‖ ≤ ‖DC b (x : ℂ)‖ * Real.exp (2 * ‖u‖) ^ (2 * b + 1) ∧
      ‖DC b (x : ℂ)‖ ≤ ‖DC b ((x : ℂ) + u)‖ * Real.exp (2 * ‖u‖) ^ (2 * b + 1) := by
  induction b with
  | zero =>
    have h : 1 ≤ x := by simpa using hx
    simpa [DC] using factor_norm_distortion x u h hu
  | succ b ih =>
    have hcast : ((↑(b + 1 : ℕ) : ℝ) : ℂ) = (↑(b + 1 : ℕ) : ℂ) := by norm_cast
    have hle : (b : ℝ) + 1 ≤ x := by
      rw [Nat.cast_succ] at hx
      linarith only [hx]
    have hn : (0 : ℝ) ≤ ↑(b + 1 : ℕ) := Nat.cast_nonneg _
    have hm := factor_norm_distortion (x - ↑(b + 1 : ℕ)) u (by linarith only [hx]) hu
    have hp := factor_norm_distortion (x + ↑(b + 1 : ℕ)) u (by linarith only [hx, hn]) hu
    rw [Complex.ofReal_sub, hcast, show (x : ℂ) - (↑(b + 1 : ℕ) : ℂ) + u =
      (x : ℂ) + u - (↑(b + 1 : ℕ) : ℂ) by ring] at hm
    rw [Complex.ofReal_add, hcast, show (x : ℂ) + (↑(b + 1 : ℕ) : ℂ) + u =
      (x : ℂ) + u + (↑(b + 1 : ℕ) : ℂ) by ring] at hp
    rw [DC_succ, DC_succ, show 2 * (b + 1) + 1 = (2 * b + 1) + 2 by omega]
    have hE := (Real.exp_pos (2 * ‖u‖)).le
    exact ⟨combine_distortion hE (ih hle).1 hm.1 hp.1,
      combine_distortion hE (ih hle).2 hm.2 hp.2⟩

end UniformOddZeta.Sampling
