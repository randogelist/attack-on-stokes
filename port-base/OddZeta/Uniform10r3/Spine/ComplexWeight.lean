import OddZeta.Uniform10r3.Spine.Truncation
import OddZeta.Uniform10r3.Spine.Telescope

/-! The complex rational weight is holomorphic on the right half-plane
beyond its last possible pole. Real Taylor coefficients are the restrictions
of its complex Taylor coefficients at the sampling points. -/
noncomputable section
namespace UniformOddZeta.Sampling
open Filter Topology

def DC (b : ℕ) (z : ℂ) : ℂ :=
  z * ∏ j ∈ Finset.range b, (z - (↑(j + 1 : ℕ) : ℂ)) * (z + (↑(j + 1 : ℕ) : ℂ))

def wc (r t : ℕ) (z : ℂ) : ℂ :=
  z * DC (M t) z ^ r / DC (poleEnd t) z ^ cutoff r

theorem DC_succ (b : ℕ) (z : ℂ) :
    DC (b + 1) z = DC b z *
      ((z - (↑(b + 1 : ℕ) : ℂ)) * (z + (↑(b + 1 : ℕ) : ℂ))) := by
  simp only [DC, Finset.prod_range_succ, mul_assoc]

theorem DC_ofReal (b : ℕ) (x : ℝ) : DC b (x : ℂ) = (D b x : ℂ) := by
  induction b with
  | zero => simp [DC, D]
  | succ b ih =>
    rw [DC_succ, D_succ, ih]
    push_cast <;> rfl

theorem wc_ofReal (r t : ℕ) (x : ℝ) : wc r t (x : ℂ) = (weight r t x : ℂ) := by
  unfold wc weight
  rw [DC_ofReal, DC_ofReal]
  push_cast <;> rfl

theorem DC_ne (b : ℕ) (z : ℂ) (hz : (b : ℝ) < z.re) : DC b z ≠ 0 := by
  have hp : 0 < z.re := lt_of_le_of_lt (Nat.cast_nonneg _) hz
  have h0 : z ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hp
    exact (lt_irrefl _ hp)
  unfold DC
  refine mul_ne_zero h0 (Finset.prod_ne_zero_iff.mpr ?_)
  intro j hj
  have hb : (↑(j + 1 : ℕ) : ℝ) ≤ b := by
    exact_mod_cast (show j + 1 ≤ b from Finset.mem_range.mp hj)
  have hc : ((↑(j + 1 : ℕ) : ℂ)).re = (↑(j + 1 : ℕ) : ℝ) := by
    have cast (n : ℕ) : ((n : ℝ) : ℂ) = (n : ℂ) := by norm_cast
    rw [← cast (j + 1), Complex.ofReal_re]
  have hpos : (0 : ℝ) ≤ (↑(j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  apply mul_ne_zero
  · intro he
    have hh := congrArg Complex.re he
    rw [Complex.sub_re, hc, Complex.zero_re] at hh
    linarith only [hh, hb, hz]
  · intro he
    have hh := congrArg Complex.re he
    rw [Complex.add_re, hc, Complex.zero_re] at hh
    linarith only [hh, hpos, hp]

theorem DC_analytic (b : ℕ) (z : ℂ) : AnalyticAt ℂ (DC b) z := by
  have hi : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
  induction b with
  | zero =>
    rw [show DC 0 = (fun w : ℂ => w) by funext w; simp [DC]]
    exact hi
  | succ b ih =>
    have hc : AnalyticAt ℂ (fun _ : ℂ => (↑(b + 1 : ℕ) : ℂ)) z := analyticAt_const
    rw [show DC (b + 1) = fun w => DC b w *
      ((w - (↑(b + 1 : ℕ) : ℂ)) * (w + (↑(b + 1 : ℕ) : ℂ))) from funext (DC_succ b)]
    exact ih.fun_mul ((hi.fun_sub hc).fun_mul (hi.fun_add hc))

theorem wc_analytic (r t : ℕ) (z : ℂ) (hz : (M t : ℝ) < z.re) :
    AnalyticAt ℂ (wc r t) z := by
  have hi : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
  have ha : (poleEnd t : ℝ) ≤ (M t : ℝ) := by
    exact_mod_cast (show poleEnd t ≤ M t by unfold poleEnd M; omega)
  exact (hi.fun_mul ((DC_analytic (M t) z).fun_pow r)).fun_div
    ((DC_analytic (poleEnd t) z).fun_pow (cutoff r))
    (pow_ne_zero _ (DC_ne _ z (ha.trans_lt hz)))

theorem re_gt_of_closedBall (t m : ℕ) {R : ℝ} (hR : R < 1) {z : ℂ}
    (hz : z ∈ Metric.closedBall (endpoint t m : ℂ) R) : (M t : ℝ) < z.re := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have h := (Complex.abs_re_le_norm (z - (endpoint t m : ℂ))).trans hz
  rw [Complex.sub_re, Complex.ofReal_re, abs_le] at h
  have hm : (M t : ℝ) + 1 ≤ endpoint t m := by
    unfold endpoint
    exact_mod_cast (show M t + 1 ≤ M t + 1 + m by omega)
  linarith only [h.1, hm, hR]

theorem wc_differentiableOn (r t m : ℕ) {R : ℝ} (hR : R < 1) :
    DifferentiableOn ℂ (wc r t) (Metric.closedBall (endpoint t m : ℂ) R) := by
  intro z hz
  exact (wc_analytic r t z (re_gt_of_closedBall t m hR hz)).differentiableAt.differentiableWithinAt

theorem wc_monomial_differentiableOn (r t e m : ℕ) {R : ℝ} (hR : R < 1) :
    DifferentiableOn ℂ (fun z : ℂ => wc r t z * (z ^ 2) ^ e)
      (Metric.closedBall (endpoint t m : ℂ) R) := by
  intro z hz
  have hi : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
  have hw := wc_analytic r t z (re_gt_of_closedBall t m hR hz)
  exact (hw.fun_mul ((hi.fun_pow 2).fun_pow e)).differentiableAt.differentiableWithinAt

/-- An analytic extension that agrees on a real ray has the same derivatives
there, in every order. The induction differentiates agreement on a neighborhood. -/
theorem iteratedDeriv_ofReal (n : ℕ) (a : ℝ) (f : ℝ → ℝ) (g : ℂ → ℂ)
    (hg : ∀ y : ℝ, a < y → AnalyticAt ℂ g (y : ℂ))
    (he : ∀ y : ℝ, a < y → (f y : ℂ) = g (y : ℂ))
    (x : ℝ) (hx : a < x) :
    (↑(iteratedDeriv n f x : ℝ) : ℂ) = iteratedDeriv n g (x : ℂ) := by
  induction n generalizing f g with
  | zero => simpa only [iteratedDeriv_zero] using he x hx
  | succ n ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    refine ih (deriv f) (deriv g) (fun y hy => (hg y hy).deriv) ?_
    intro y hy
    have hc : HasDerivAt g (deriv g (y : ℂ)) (y : ℂ) :=
      (hg y hy).differentiableAt.hasDerivAt
    have hr : HasDerivAt f (deriv g (y : ℂ)).re y := by
      apply hc.real_of_complex.congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds hy] with u hu
      exact congrArg Complex.re (he u hu)
    have hcomp : HasDerivAt (fun u : ℝ => (f u : ℂ)) (deriv g (y : ℂ)) y :=
      hc.comp_ofReal.congr_of_eventuallyEq ((eventually_gt_nhds hy).mono fun u hu => he u hu)
    exact hr.differentiableAt.hasDerivAt.ofReal_comp.unique hcomp

theorem summand_complex (r t e m : ℕ) :
    (summand r t e m : ℂ) =
      iteratedDeriv (r - 1) (fun z : ℂ => wc r t z * (z ^ 2) ^ e) (endpoint t m : ℂ) /
        (Nat.factorial (r - 1) : ℂ) := by
  have hx : (M t : ℝ) < endpoint t m := by
    unfold endpoint
    exact_mod_cast (show M t < M t + 1 + m by omega)
  unfold summand
  have cast (n : ℕ) : ((n : ℝ) : ℂ) = (n : ℂ) := by norm_cast
  rw [Complex.ofReal_div, cast (Nat.factorial (r - 1))]
  refine congrArg (fun w : ℂ => w / (Nat.factorial (r - 1) : ℂ))
    (iteratedDeriv_ofReal (r - 1) (M t : ℝ)
      (fun x : ℝ => weight r t x * (x ^ 2) ^ e)
      (fun z : ℂ => wc r t z * (z ^ 2) ^ e) ?_ ?_ (endpoint t m) hx)
  · intro y hy
    have hi : AnalyticAt ℂ (fun z : ℂ => z) (y : ℂ) := analyticAt_id
    exact (wc_analytic r t (y : ℂ) hy).fun_mul ((hi.fun_pow 2).fun_pow e)
  · intro y _
    rw [wc_ofReal, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]

end UniformOddZeta.Sampling
