import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.Core

/-!
The polynomials A, J and P in the disk certificate. Each coefficient comes
from a pair of integers scaled by one million. The last estimate bounds
the residual A − P · J on the outer disk by exact coefficient arithmetic.
-/

noncomputable section
namespace BKQ

private def p0 : ℂ := (⟨118433, 1476⟩ : ℂ) / 1000000
private def p1 : ℂ := (⟨741751, -40401⟩ : ℂ) / 1000000
private def p2 : ℂ := (⟨310168, 55126⟩ : ℂ) / 1000000
private def p3 : ℂ := (⟨75804, 23559⟩ : ℂ) / 1000000
private def p4 : ℂ := (⟨13587, 5151⟩ : ℂ) / 1000000

/-- Quartic in the displacement from the disk center. -/
def diskPoly (z : ℂ) : ℂ :=
  p0 + p1 * z + p2 * z ^ 2 + p3 * z ^ 3 + p4 * z ^ 4

private theorem p0_bound : ‖p0 - 1 / 8‖ ≤ 68 / 10000 := by
  rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
  simp only [p0, Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  norm_num

private theorem p1_bound : ‖p1 - 3 / 4‖ ≤ 413 / 10000 := by
  rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
  simp only [p1, Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  norm_num

private theorem p2_bound : ‖p2‖ ≤ 3152 / 10000 := by
  rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
  simp only [p2, Complex.div_ofNat_re, Complex.div_ofNat_im]
  norm_num

private theorem p3_bound : ‖p3‖ ≤ 795 / 10000 := by
  rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
  simp only [p3, Complex.div_ofNat_re, Complex.div_ofNat_im]
  norm_num

private theorem p4_bound : ‖p4‖ ≤ 146 / 10000 := by
  rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
  simp only [p4, Complex.div_ofNat_re, Complex.div_ofNat_im]
  norm_num

private theorem poly_add {x y : ℂ} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x + y‖ ≤ a + b :=
  (norm_add_le _ _).trans (add_le_add hx hy)

private theorem poly_mul {x y : ℂ} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x * y‖ ≤ a * b := by
  rw [norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

private theorem poly_pow {z : ℂ} (hz : ‖z‖ ≤ 22 / 100) (k : ℕ) :
    ‖z ^ k‖ ≤ (22 / 100 : ℝ) ^ k := by
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hz k

/-- Subtracting the affine part leaves room for the error in H − P. -/
theorem diskPoly_size (z : ℂ) (hz : ‖z‖ ≤ 22 / 100) :
    ‖diskPoly z - 1 / 8 - (3 / 4 : ℂ) * z‖ ≤ 67 / 2000 := by
  have he : diskPoly z - 1 / 8 - (3 / 4 : ℂ) * z =
      (p0 - 1 / 8) + (p1 - 3 / 4) * z + p2 * z ^ 2 + p3 * z ^ 3 + p4 * z ^ 4 := by
    unfold diskPoly
    ring
  rw [he]
  have h1 := poly_add p0_bound (poly_mul p1_bound hz)
  have h2 := poly_add h1 (poly_mul p2_bound (poly_pow hz 2))
  have h3 := poly_add h2 (poly_mul p3_bound (poly_pow hz 3))
  have h4 := poly_add h3 (poly_mul p4_bound (poly_pow hz 4))
  exact h4.trans (by norm_num)

private theorem diskPoly_hasDeriv (z : ℂ) :
    HasDerivAt diskPoly
      (p1 + p2 * (2 * z) + p3 * (3 * z ^ 2) + p4 * (4 * z ^ 3)) z := by
  have h1 : HasDerivAt (fun w : ℂ => p0 + p1 * w) p1 z := by
    simpa using ((hasDerivAt_id' z).const_mul p1).const_add p0
  have h2 : HasDerivAt (fun w : ℂ => p2 * w ^ 2) (p2 * (2 * z)) z := by
    simpa using (hasDerivAt_pow 2 z).const_mul p2
  have h3 : HasDerivAt (fun w : ℂ => p3 * w ^ 3) (p3 * (3 * z ^ 2)) z := by
    simpa using (hasDerivAt_pow 3 z).const_mul p3
  have h4 : HasDerivAt (fun w : ℂ => p4 * w ^ 4) (p4 * (4 * z ^ 3)) z := by
    simpa using (hasDerivAt_pow 4 z).const_mul p4
  exact ((h1.add h2).add h3).add h4

theorem diskPoly_diff : Differentiable ℂ diskPoly :=
  fun z => (diskPoly_hasDeriv z).differentiableAt

/-- The derivative deviation is bounded by the coefficient majorant
0.0413 + 2 · 0.3152 · r + 3 · 0.0795 · r² + 4 · 0.0146 · r³. -/
theorem diskPoly_deriv (z : ℂ) (hz : ‖z‖ ≤ 22 / 100) :
    ‖deriv diskPoly z - 3 / 4‖ ≤ 193 / 1000 := by
  have he : deriv diskPoly z - 3 / 4 =
      (p1 - 3 / 4) + p2 * (2 * z) + p3 * (3 * z ^ 2) + p4 * (4 * z ^ 3) := by
    rw [(diskPoly_hasDeriv z).deriv]
    ring
  rw [he]
  have h2 := poly_add p1_bound (poly_mul p2_bound
    (poly_mul (show ‖(2 : ℂ)‖ ≤ 2 by norm_num) hz))
  have h3 := poly_add h2 (poly_mul p3_bound
    (poly_mul (show ‖(3 : ℂ)‖ ≤ 3 by norm_num) (poly_pow hz 2)))
  have h4 := poly_add h3 (poly_mul p4_bound
    (poly_mul (show ‖(4 : ℂ)‖ ≤ 4 by norm_num) (poly_pow hz 3)))
  exact h4.trans (by norm_num)

/-! ## Outer disk

The two quartics below have coefficients in units of one millionth.
The product P · J therefore has coefficients in units of 10⁻¹².
-/

private def a0 : ℂ := (⟨123345, 28618⟩ : ℂ) / 1000000
private def a1 : ℂ := (⟨688090, 81694⟩ : ℂ) / 1000000
private def a2 : ℂ := (⟨-271510, -87139⟩ : ℂ) / 1000000
private def a3 : ℂ := (⟨70233, 42412⟩ : ℂ) / 1000000
private def a4 : ℂ := (⟨-12835, -13508⟩ : ℂ) / 1000000

def diskA (z : ℂ) : ℂ :=
  a0 + a1 * z + a2 * z ^ 2 + a3 * z ^ 3 + a4 * z ^ 4

private def j0 : ℂ := (⟨1044326, 228622⟩ : ℂ) / 1000000
private def j1 : ℂ := (⟨-813382, -375688⟩ : ℂ) / 1000000
private def j2 : ℂ := (⟨304401, 251085⟩ : ℂ) / 1000000
private def j3 : ℂ := (⟨-67997, -101331⟩ : ℂ) / 1000000
private def j4 : ℂ := (⟨8093, 28633⟩ : ℂ) / 1000000

def diskJ (z : ℂ) : ℂ :=
  j0 + j1 * z + j2 * z ^ 2 + j3 * z ^ 3 + j4 * z ^ 4

private theorem outer_pow {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) (m : ℕ) :
    ‖z ^ m‖ ≤ (1 / 4 : ℝ) ^ m := by
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hz m

theorem diskJ_lower (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) : (791 / 1000 : ℝ) ≤ (diskJ z).re := by
  have hc : j0.re = 1044326 / 1000000 := by norm_num [j0]
  have hj1 : ‖j1‖ ≤ 896 / 1000 := by
    rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
    norm_num [j1]
  have hj2 : ‖j2‖ ≤ 395 / 1000 := by
    rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
    norm_num [j2]
  have hj3 : ‖j3‖ ≤ 123 / 1000 := by
    rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
    norm_num [j3]
  have hj4 : ‖j4‖ ≤ 30 / 1000 := by
    rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
    norm_num [j4]
  have hdev : ‖diskJ z - j0‖ ≤ 251 / 1000 := by
    have he : diskJ z - j0 = j1 * z + j2 * z ^ 2 + j3 * z ^ 3 + j4 * z ^ 4 := by
      unfold diskJ
      ring
    rw [he]
    have h2 := poly_add (poly_mul hj1 hz) (poly_mul hj2 (outer_pow hz 2))
    have h3 := poly_add h2 (poly_mul hj3 (outer_pow hz 3))
    have h4 := poly_add h3 (poly_mul hj4 (outer_pow hz 4))
    exact h4.trans (by norm_num)
  have hlo := (abs_le.mp ((Complex.abs_re_le_norm (diskJ z - j0)).trans hdev)).1
  rw [Complex.sub_re, hc] at hlo
  linarith

theorem diskPoly_outer (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) : ‖diskPoly z‖ ≤ 1 / 3 := by
  have hp0 : ‖p0‖ ≤ 1185 / 10000 := by
    rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
    norm_num [p0]
  have hp1 : ‖p1‖ ≤ 743 / 1000 := by
    rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
    norm_num [p1]
  have h1 := poly_add hp0 (poly_mul hp1 hz)
  have h2 := poly_add h1 (poly_mul p2_bound (outer_pow hz 2))
  have h3 := poly_add h2 (poly_mul p3_bound (outer_pow hz 3))
  have h4 := poly_add h3 (poly_mul p4_bound (outer_pow hz 4))
  unfold diskPoly
  exact h4.trans (by norm_num)

/-! ## Exact convolution for A − P · J -/

private def res0 : ℂ := a0 - (p0 * j0)
private def res1 : ℂ := a1 - (p0 * j1 + p1 * j0)
private def res2 : ℂ := a2 - (p0 * j2 + p1 * j1 + p2 * j0)
private def res3 : ℂ := a3 - (p0 * j3 + p1 * j2 + p2 * j1 + p3 * j0)
private def res4 : ℂ := a4 - (p0 * j4 + p1 * j3 + p2 * j2 + p3 * j1 + p4 * j0)
private def res5 : ℂ := -(p1 * j4 + p2 * j3 + p3 * j2 + p4 * j1)
private def res6 : ℂ := -(p2 * j4 + p3 * j3 + p4 * j2)
private def res7 : ℂ := -(p3 * j4 + p4 * j3)
private def res8 : ℂ := -(p4 * j4)

set_option maxHeartbeats 600000 in
private theorem residual_expansion (z : ℂ) :
    diskA z - diskPoly z * diskJ z =
      res0 + res1 * z + res2 * z ^ 2 + res3 * z ^ 3 + res4 * z ^ 4 +
      res5 * z ^ 5 + res6 * z ^ 6 + res7 * z ^ 7 + res8 * z ^ 8 := by
  unfold diskA diskPoly diskJ res0 res1 res2 res3 res4 res5 res6 res7 res8
  ring

/-- Each pair (u, v) below gives the exact numerator of the corresponding
coefficient. The last inequality uses only squared rational coordinates. -/
private theorem residual_coef {w : ℂ} {b : ℝ} (u v : ℝ)
    (hu : w.re = u / 1000000000000) (hv : w.im = v / 1000000000000)
    (hb : 0 ≤ b ∧ (u / 1000000000000) ^ 2 + (v / 1000000000000) ^ 2 ≤ b ^ 2) :
    ‖w‖ ≤ b := by
  rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply, hu, hv]
  simpa only [pow_two] using hb

private theorem res0_bound : ‖res0‖ ≤ 3 / 10000000 := by
  refine residual_coef (-215086) 185498 ?_ ?_ ?_ <;>
    norm_num [res0, a0, p0, j0]

private theorem res1_bound : ‖res1‖ ≤ 6 / 10000000 := by
  refine residual_coef 342670 (-373660) ?_ ?_ ?_ <;>
    norm_num [res1, a1, p0, j1, p1, j0]

private theorem res2_bound : ‖res2‖ ≤ 12 / 10000000 := by
  refine residual_coef 1070201 (-285747) ?_ ?_ ?_ <;>
    norm_num [res2, a2, p0, j2, p1, j1, p2, j0]

private theorem res3_bound : ‖res3‖ ≤ 4 / 10000000 := by
  refine residual_coef (-398009) 6255 ?_ ?_ ?_ <;>
    norm_num [res3, a3, p0, j3, p1, j2, p2, j1, p3, j0]

private theorem res4_bound : ‖res4‖ ≤ 1 / 1000000 := by
  refine residual_coef 512955 753971 ?_ ?_ ?_ <;>
    norm_num [res4, a4, p0, j4, p1, j3, p2, j2, p3, j1, p4, j0]

private theorem res5_bound : ‖res5‖ ≤ 27 / 10000 := by
  refine residual_coef 301478571 (-2643981821) ?_ ?_ ?_ <;>
    norm_num [res5, p1, j4, p2, j3, p3, j2, p4, j1]

private theorem res6_bound : ‖res6‖ ≤ 52 / 10000 := by
  refine residual_coef (-1007136859) (-5023400061) ?_ ?_ ?_ <;>
    norm_num [res6, p2, j4, p3, j3, p4, j2]

private theorem res7_bound : ‖res7‖ ≤ 8 / 10000 := by
  refine residual_coef 463002333 (-634122075) ?_ ?_ ?_ <;>
    norm_num [res7, p3, j4, p4, j3]

private theorem res8_bound : ‖res8‖ ≤ 5 / 10000 := by
  refine residual_coef 37528992 (-430723614) ?_ ?_ ?_ <;>
    norm_num [res8, p4, j4]

theorem disk_residual_outer (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) :
    ‖diskA z - diskPoly z * diskJ z‖ ≤ 1 / 200000 := by
  rw [residual_expansion]
  have h1 := poly_add res0_bound (poly_mul res1_bound hz)
  have h2 := poly_add h1 (poly_mul res2_bound (outer_pow hz 2))
  have h3 := poly_add h2 (poly_mul res3_bound (outer_pow hz 3))
  have h4 := poly_add h3 (poly_mul res4_bound (outer_pow hz 4))
  have h5 := poly_add h4 (poly_mul res5_bound (outer_pow hz 5))
  have h6 := poly_add h5 (poly_mul res6_bound (outer_pow hz 6))
  have h7 := poly_add h6 (poly_mul res7_bound (outer_pow hz 7))
  have h8 := poly_add h7 (poly_mul res8_bound (outer_pow hz 8))
  exact h8.trans (by norm_num)

theorem diskA_large (z : ℂ) (hz : ‖z‖ ≤ 3 / 2) : ‖diskA z‖ ≤ 100 := by
  have hp (m : ℕ) : ‖z ^ m‖ ≤ (3 / 2 : ℝ) ^ m := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hz m
  have hc0 : ‖a0‖ ≤ 2 := by
    rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
    norm_num [a0]
  have hc1 : ‖a1‖ ≤ 2 := by
    rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
    norm_num [a1]
  have hc2 : ‖a2‖ ≤ 2 := by
    rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
    norm_num [a2]
  have hc3 : ‖a3‖ ≤ 2 := by
    rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
    norm_num [a3]
  have hc4 : ‖a4‖ ≤ 2 := by
    rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
    norm_num [a4]
  have h1 := poly_add hc0 (poly_mul hc1 hz)
  have h2 := poly_add h1 (poly_mul hc2 (hp 2))
  have h3 := poly_add h2 (poly_mul hc3 (hp 3))
  have h4 := poly_add h3 (poly_mul hc4 (hp 4))
  unfold diskA
  exact h4.trans (by norm_num)

theorem diskJ_large (z : ℂ) (hz : ‖z‖ ≤ 3 / 2) : ‖diskJ z‖ ≤ 100 := by
  have hp (m : ℕ) : ‖z ^ m‖ ≤ (3 / 2 : ℝ) ^ m := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hz m
  have hc0 : ‖j0‖ ≤ 2 := by
    rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
    norm_num [j0]
  have hc1 : ‖j1‖ ≤ 2 := by
    rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
    norm_num [j1]
  have hc2 : ‖j2‖ ≤ 2 := by
    rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
    norm_num [j2]
  have hc3 : ‖j3‖ ≤ 2 := by
    rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
    norm_num [j3]
  have hc4 : ‖j4‖ ≤ 2 := by
    rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
    norm_num [j4]
  have h1 := poly_add hc0 (poly_mul hc1 hz)
  have h2 := poly_add h1 (poly_mul hc2 (hp 2))
  have h3 := poly_add h2 (poly_mul hc3 (hp 3))
  have h4 := poly_add h3 (poly_mul hc4 (hp 4))
  unfold diskJ
  exact h4.trans (by norm_num)

end BKQ
end
