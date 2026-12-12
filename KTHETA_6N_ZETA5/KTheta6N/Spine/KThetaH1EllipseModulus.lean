import Mathlib

/-!
UNCOMPILED RESEARCH CANDIDATE. Algebraic part of an alternative route to
the clipped arcsine estimate. This file does not establish the complex
arcsine-potential formula or H1. The source-level scalar modulus below is
limited to small increments and has not been compiler-checked.
-/

namespace KTheta.H1EllipseModulus
noncomputable section

/-- Inverse of x ↦ (x + x⁻¹)/2 on [1,∞). -/
def ellipseF (x : ℝ) : ℝ := x + Real.sqrt (x^2-1)

theorem ellipseF_positive {x : ℝ} (hx : 1 ≤ x) : 0 < ellipseF x := by
  unfold ellipseF
  have h := Real.sqrt_nonneg (x^2-1)
  linarith

theorem ellipseF_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    ellipseF x ≤ ellipseF y := by
  have hsq : x^2-1 ≤ y^2-1 := by
    nlinarith [sq_nonneg (y-x)]
  have hroot := Real.sqrt_le_sqrt hsq
  unfold ellipseF
  linarith

/-- Algebraic root-to-ellipse identity. This supplies the final scalar
step once a complex arcsine factorization has identified q and q⁻¹. -/
theorem ellipseF_focal_of_radius (q : ℝ) (hq : 0 < q) :
    ellipseF ((q+q⁻¹)/2) = max q q⁻¹ := by
  have hsq : ((q+q⁻¹)/2)^2-1 = ((q-q⁻¹)/2)^2 := by
    field_simp [ne_of_gt hq]
    <;> ring
  unfold ellipseF
  rw [hsq, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rcases le_total q q⁻¹ with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- The multiplicative comparison behind the focal-distance modulus. -/
theorem ellipseF_mul_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    ellipseF (x*y) ≤ ellipseF x * ellipseF y := by
  let a : ℝ := Real.sqrt (x^2-1)
  let b : ℝ := Real.sqrt (y^2-1)
  let c : ℝ := Real.sqrt ((x*y)^2-1)
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have ha2 : a^2 = x^2-1 := by
    dsimp [a]; exact Real.sq_sqrt (by nlinarith)
  have hb2 : b^2 = y^2-1 := by
    dsimp [b]; exact Real.sq_sqrt (by nlinarith)
  have hxy : 1 ≤ x*y := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have hc2 : c^2 = (x*y)^2-1 := by
    dsimp [c]; exact Real.sq_sqrt (by nlinarith)
  have hab2 : (a*b)^2 = (x^2-1)*(y^2-1) := by
    rw [mul_pow, ha2, hb2]
  have hxb2 : (x*b)^2 = x^2*(y^2-1) := by
    rw [mul_pow, hb2]
  have hya2 : (y*a)^2 = y^2*(x^2-1) := by
    rw [mul_pow, ha2]
  have hcross : 0 ≤ x*y*a*b :=
    mul_nonneg (mul_nonneg (mul_nonneg hx0 hy0) ha) hb
  have hsum : 0 ≤ x*b+y*a := by positivity
  have hsquares : c^2 ≤ (x*b+y*a)^2 := by
    nlinarith [sq_nonneg (a*b)]
  have hroot : c ≤ x*b+y*a := by nlinarith
  change x*y+c ≤ (x+a)*(y+b)
  nlinarith [mul_nonneg ha hb]

/-- A change of the focal distance by d is controlled by the universal
factor ellipseF(1+d), independently of the starting point. -/
theorem ellipseF_add_le {x d : ℝ} (hx : 1 ≤ x) (hd : 0 ≤ d) :
    ellipseF (x+d) ≤ ellipseF x * ellipseF (1+d) := by
  have hxadd : 1 ≤ x+d := by linarith
  have hinput : x+d ≤ x*(1+d) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) hd]
  exact (ellipseF_mono hxadd hinput).trans
    (ellipseF_mul_le hx (by linarith))

/-- Once the one-variable logarithmic modulus is available, it transfers
to arbitrary focal distances. The modulus remains an explicit premise. -/
theorem log_ellipse_modulus_of_origin_bound (x y d : ℝ)
    (hx : 1 ≤ x) (hxy : 1 ≤ y) (hd : 0 ≤ d) (hy : y ≤ x+d)
    (hmod : Real.log (ellipseF (1+d)) ≤ Real.sqrt (2*d)) :
    Real.log (ellipseF y) - Real.log (ellipseF x) ≤ Real.sqrt (2*d) := by
  have hxpos := ellipseF_positive hx
  have hypos := ellipseF_positive hxy
  have hdpos : 0 < ellipseF (1+d) := ellipseF_positive (by linarith)
  have hfactor : ellipseF y ≤ ellipseF x * ellipseF (1+d) :=
    (ellipseF_mono hxy hy).trans (ellipseF_add_le hx hd)
  have hlog := Real.log_le_log hypos hfactor
  rw [Real.log_mul (ne_of_gt hxpos) (ne_of_gt hdpos)] at hlog
  linarith

/-- An elementary small-increment bound sufficient for eventual H1. It
uses log q ≤ q−1 and requires only d ≤ 1/16; the general arcosh estimate
is not needed. -/
theorem log_origin_bound_small (d : ℝ) (hd : 0 ≤ d) (hdsmall : d ≤ 1/16) :
    Real.log (ellipseF (1+d)) ≤ 2 * Real.sqrt d := by
  let u : ℝ := Real.sqrt d
  let v : ℝ := Real.sqrt (2*d+d^2)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hu2 : u^2 = d := by dsimp [u]; exact Real.sq_sqrt hd
  have hv2 : v^2 = 2*d+d^2 := by
    dsimp [v]; exact Real.sq_sqrt (by nlinarith)
  have hule : u ≤ 1/4 := by nlinarith
  have hd2 : d^2 ≤ d/16 := by
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hdsmall)]
  have hvle : v ≤ (3/2:ℝ)*u := by nlinarith
  have hdu : d ≤ u/4 := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hule)]
  have hfpos := ellipseF_positive (show (1:ℝ) ≤ 1+d by linarith)
  have hlog := Real.log_le_sub_one_of_pos hfpos
  have hid : (1+d)^2-1 = 2*d+d^2 := by ring
  unfold ellipseF at hlog
  rw [hid] at hlog
  unfold ellipseF
  rw [hid]
  change Real.log (1+d+v) ≤ 2*u
  nlinarith

/-- Eventual-scale focal modulus, with no analytic premise beyond the
elementary upper bound on the dimensionless displacement d. -/
theorem log_ellipse_modulus_small (x y d : ℝ)
    (hx : 1 ≤ x) (hy0 : 1 ≤ y) (hd : 0 ≤ d) (hdsmall : d ≤ 1/16)
    (hy : y ≤ x+d) :
    Real.log (ellipseF y) - Real.log (ellipseF x) ≤ 2*Real.sqrt d := by
  have hypos := ellipseF_positive hy0
  have hxpos := ellipseF_positive hx
  have hdpos : 0 < ellipseF (1+d) := ellipseF_positive (by linarith)
  have hfactor := (ellipseF_mono hy0 hy).trans (ellipseF_add_le hx hd)
  have hlog := Real.log_le_log hypos hfactor
  rw [Real.log_mul (ne_of_gt hxpos) (ne_of_gt hdpos)] at hlog
  linarith [log_origin_bound_small d hd hdsmall]

end
end KTheta.H1EllipseModulus
