import RiemannWetzel.Spine.Common

/-!
# The Riemann reference function for the Riemann–Wetzel problem

The definitions of `Fn`, `half` and `RealEven` come from the common interface.
We use Mathlib's pole-subtracted completed zeta. The two polar corrections
become the constant 1 in the numerator, including at the removable points.

The key bound is obtained directly from the modified theta kernel. Its
Mellin norm on a symmetric strip is bounded by the sum of its real values
at the two endpoints. This avoids separate estimates of the two incomplete
gamma integrals. The factorization and growth obligations are isolated below.
-/

noncomputable section

open Filter Set MeasureTheory HurwitzZeta
open scoped Topology ComplexConjugate BigOperators

namespace RiemannWetzel

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Entire Riemann xi, including its values at both removable points. -/
def xi : Fn := fun s => (1 + s * (s - 1) * completedRiemannZeta₀ s) / 2

@[simp] theorem xi_zero : xi 0 = 1 / 2 := by simp [xi]

@[simp] theorem xi_one : xi 1 = 1 / 2 := by simp [xi]

theorem xi_ne_zero : xi ≠ 0 := by
  intro h
  have he := congrFun h 0
  norm_num [xi] at he

theorem xi_differentiable : Differentiable ℂ xi := by
  have hi : Differentiable ℂ (fun s : ℂ => s) := differentiable_id
  have ho : Differentiable ℂ (fun _ : ℂ => (1 : ℂ)) := differentiable_const _
  simp only [xi, div_eq_mul_inv]
  exact (ho.add ((hi.mul (hi.sub ho)).mul differentiable_completedZeta₀)).mul_const _

theorem xi_analytic : AnalyticOnNhd ℂ xi univ :=
  Complex.analyticOnNhd_univ_iff_differentiable.mpr xi_differentiable

theorem xi_order_ne_top (s : ℂ) : analyticOrderAt xi s ≠ ⊤ := by
  intro h
  exact xi_ne_zero ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s
    (fun z => xi_analytic z (mem_univ z))).mp h)

theorem xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  simp only [xi, completedRiemannZeta₀_one_sub]
  ring

theorem xi_center_even (z : ℂ) : xi (half - z) = xi (half + z) := by
  rw [show half - z = 1 - (half + z) by unfold half; ring, xi_one_sub]

theorem xi_eq_completed {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    xi s = s * (s - 1) / 2 * completedRiemannZeta s := by
  have h : 1 - s ≠ 0 := sub_ne_zero.mpr h₁.symm
  rw [xi, completedRiemannZeta_eq]
  field_simp
  <;> ring

/-- The usual gamma-zeta formula on its right half-plane of regularity. -/
theorem xi_eq_gamma_zeta {s : ℂ} (hs : 0 < s.re) (h₁ : s ≠ 1) :
    xi s = s * (s - 1) / 2 * (Complex.Gammaℝ s * riemannZeta s) := by
  have h₀ := Complex.ne_zero_of_re_pos hs
  rw [xi_eq_completed h₀ h₁, riemannZeta_def_of_ne_zero h₀,
    mul_div_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos hs)]

theorem xi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : xi s ≠ 0 := by
  by_cases h : s = 1
  · rw [h, xi_one]
    norm_num
  have hp := lt_of_lt_of_le zero_lt_one hs
  rw [xi_eq_gamma_zeta hp h]
  exact mul_ne_zero
    (div_ne_zero (mul_ne_zero (Complex.ne_zero_of_re_pos hp)
      (sub_ne_zero.mpr h)) two_ne_zero)
    (mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hp)
      (riemannZeta_ne_zero_of_one_le_re hs))

theorem xi_zero_strip {s : ℂ} (h : xi s = 0) : 0 < s.re ∧ s.re < 1 := by
  constructor
  · by_contra! hle
    have hu : 1 ≤ (1 - s).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    exact xi_ne_zero_of_one_le_re hu ((xi_one_sub s).trans h)
  · exact lt_of_not_ge (fun hs => xi_ne_zero_of_one_le_re hs h)

/-- The strip together with discreteness suffices for finiteness of bands.
No assumption on multiplicities or locations within the strip is needed. -/
theorem xi_band_finite (T : ℝ) :
    {s : ℂ | xi s = 0 ∧ 0 < s.im ∧ s.im ≤ T}.Finite := by
  let K := Metric.closedBall (0 : ℂ) (1 + T)
  have hc : IsCompact K := isCompact_closedBall _ _
  have hn : xi 0 ≠ 0 := by rw [xi_zero]; norm_num
  have hd : xi ⁻¹' ({0} : Set ℂ)ᶜ ∈ codiscreteWithin K :=
    (Filter.codiscreteWithin_mono (subset_univ K))
      (xi_analytic.preimage_zero_mem_codiscrete hn)
  refine (hc.finite_sdiff_of_mem_codiscreteWithin hd).subset ?_
  rintro s ⟨hz, hi, hT⟩
  obtain ⟨h₀, h₁⟩ := xi_zero_strip hz
  refine ⟨?_, ?_⟩
  · change s ∈ Metric.closedBall (0 : ℂ) (1 + T)
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_pos h₀, abs_of_pos hi]
    exact add_le_add h₁.le hT
  · simpa only [mem_preimage, mem_compl_iff, mem_singleton_iff, not_not] using hz

theorem xi_horizontal_bound {s : ℂ} (hs : xi s = 0) :
    |s.re - 1 / 2| ≤ 1 / 2 := by
  obtain ⟨h₀, h₁⟩ := xi_zero_strip hs
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ## The real nonnegative modified theta kernel -/

private def theta (t : ℝ) : ℂ := (hurwitzEvenFEPair 0).f_modif t

private theorem cosKernel_zero_ge {t : ℝ} (ht : 0 < t) : 1 ≤ cosKernel 0 t := by
  apply sub_nonneg.mp
  have h : HasSum (fun n : ℕ =>
      2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)) (cosKernel 0 t - 1) := by
    simpa using hasSum_nat_cosKernel₀ 0 ht
  exact ge_of_tendsto' h (fun u => Finset.sum_nonneg fun i _ => by positivity)

private theorem theta_real_nonneg {t : ℝ} (ht : 0 < t) :
    ∃ a : ℝ, 0 ≤ a ∧ theta t = (a : ℂ) := by
  have hval : theta t =
      (Ioi (1 : ℝ)).indicator (fun x => (evenKernel 0 x : ℂ) - 1) t +
      (Ioo (0 : ℝ) 1).indicator
        (fun x => (evenKernel 0 x : ℂ) - (↑(x ^ (-(1/2 : ℝ))) : ℂ)) t := by
    simp [theta, WeakFEPair.f_modif, hurwitzEvenFEPair]
  rw [hval]
  rcases lt_trichotomy t 1 with h | h | h
  · rw [indicator_of_notMem (notMem_Ioi.mpr h.le),
      indicator_of_mem (mem_Ioo.mpr ⟨ht, h⟩), zero_add]
    refine ⟨evenKernel 0 t - t ^ (-(1/2 : ℝ)), sub_nonneg.mpr ?_,
      (Complex.ofReal_sub ..).symm⟩
    rw [evenKernel_functional_equation, Real.rpow_neg ht.le,
      one_div (t ^ (1 / 2 : ℝ))]
    exact le_mul_of_one_le_right (by positivity) (cosKernel_zero_ge (one_div_pos.mpr ht))
  · subst t
    exact ⟨0, le_rfl, by simp⟩
  · rw [indicator_of_mem (mem_Ioi.mpr h),
      indicator_of_notMem (notMem_Ioo_of_ge h.le), add_zero]
    refine ⟨evenKernel 0 t - 1, sub_nonneg.mpr ?_, by simp⟩
    rw [evenKernel_eq_cosKernel_of_zero]
    exact cosKernel_zero_ge ht

private def integrand (s : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (s / 2 - 1) * theta t

private theorem integrand_integrable (s : ℂ) :
    Integrable (integrand s) (volume.restrict (Ioi (0 : ℝ))) := by
  exact ((hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin (s / 2)).1

private theorem integral_integrand (s : ℂ) :
    (∫ t in Ioi (0 : ℝ), integrand s t) = 2 * completedRiemannZeta₀ s := by
  change (∫ t in Ioi (0 : ℝ), integrand s t) =
    2 * ((∫ t in Ioi (0 : ℝ), integrand s t) / 2)
  ring

private theorem completed₀_conj (s : ℂ) :
    completedRiemannZeta₀ (conj s) = conj (completedRiemannZeta₀ s) := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [← integral_integrand]
  calc
    _ = ∫ t in Ioi (0 : ℝ), conj (integrand s t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      obtain ⟨a, _, he⟩ := theta_real_nonneg (mem_Ioi.mp ht)
      have ha : (t : ℂ).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg (mem_Ioi.mp ht).le]
        exact Real.pi_ne_zero.symm
      have hh := Complex.cpow_conj (t : ℂ) (s / 2 - 1) ha
      simp only [Complex.conj_ofReal, map_sub, map_div₀, map_ofNat, map_one] at hh
      simp only [integrand, he, map_mul, Complex.conj_ofReal, hh]
    _ = _ := by rw [integral_conj, integral_integrand, map_mul, map_ofNat]

theorem xi_conj (s : ℂ) : xi (conj s) = conj (xi s) := by
  simp only [xi, completed₀_conj, map_div₀, map_add, map_sub, map_mul, map_one, map_ofNat]

theorem xi_realEven : RealEven xi := ⟨xi_one_sub, xi_conj⟩

theorem xi_real (x : ℝ) : xi (x : ℂ) = ((xi (x : ℂ)).re : ℂ) := by
  have he := xi_conj (x : ℂ)
  rw [Complex.conj_ofReal] at he
  exact (Complex.conj_eq_iff_re.mp he.symm).symm

private theorem norm_integrand_real {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ‖integrand (x : ℂ) t‖ = (integrand (x : ℂ) t).re := by
  obtain ⟨a, ha, he⟩ := theta_real_nonneg ht
  have hv : integrand (x : ℂ) t = ((t ^ (x / 2 - 1) * a : ℝ) : ℂ) := by
    simp only [integrand, he, Complex.ofReal_mul, Complex.ofReal_cpow ht.le,
      Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
  rw [hv, Complex.norm_of_nonneg (by positivity), Complex.ofReal_re]

private theorem integral_norm_real (x : ℝ) :
    (∫ t in Ioi (0 : ℝ), ‖integrand (x : ℂ) t‖) =
      2 * (completedRiemannZeta₀ (x : ℂ)).re := by
  calc
    _ = ∫ t in Ioi (0 : ℝ), (integrand (x : ℂ) t).re :=
      setIntegral_congr_fun measurableSet_Ioi (fun _ ht => norm_integrand_real ht x)
    _ = (∫ t in Ioi (0 : ℝ), integrand (x : ℂ) t).re :=
      integral_re (integrand_integrable (x : ℂ))
    _ = _ := by rw [integral_integrand]; norm_num [Complex.mul_re]

private theorem norm_integrand {t : ℝ} (ht : 0 < t) (s : ℂ) :
    ‖integrand s t‖ = t ^ (s.re / 2 - 1) * ‖theta t‖ := by
  rw [integrand, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
    Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]

/-- The nonnegative modified kernel controls the whole vertical strip by
two real Mellin transforms. The functional equation identifies the two. -/
theorem completed₀_strip_bound (s : ℂ) (R : ℝ)
    (hl : 1 - R ≤ s.re) (hu : s.re ≤ R) :
    ‖completedRiemannZeta₀ s‖ ≤ 2 * (completedRiemannZeta₀ (R : ℂ)).re := by
  have hp (t : ℝ) (ht : 0 < t) :
      ‖integrand s t‖ ≤ ‖integrand (R : ℂ) t‖ + ‖integrand ((1-R : ℝ) : ℂ) t‖ := by
    rcases le_total 1 t with h | h
    · refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
      rw [norm_integrand ht, norm_integrand ht, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le h (by linarith)) (norm_nonneg _)
    · refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
      rw [norm_integrand ht, norm_integrand ht, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge ht h (by linarith)) (norm_nonneg _)
  have h₁ := (integrand_integrable (R : ℂ)).norm
  have h₂ := (integrand_integrable ((1-R : ℝ) : ℂ)).norm
  have he : ‖2 * completedRiemannZeta₀ s‖ ≤
      (∫ t in Ioi (0 : ℝ), ‖integrand (R : ℂ) t‖) +
        (∫ t in Ioi (0 : ℝ), ‖integrand ((1-R : ℝ) : ℂ) t‖) := by
    rw [← integral_integrand, ← integral_add h₁ h₂]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact setIntegral_mono_on (μ := volume) (s := Ioi (0 : ℝ))
      (integrand_integrable s).norm (h₁.add h₂) measurableSet_Ioi hp
  rw [norm_mul, integral_norm_real, integral_norm_real, Complex.ofReal_sub,
    Complex.ofReal_one, completedRiemannZeta₀_one_sub] at he
  norm_num at he
  linarith

/-- The endpoint at 2 is evaluated by the known value of zeta at 2. -/
theorem completed₀_two :
    completedRiemannZeta₀ 2 = (Real.pi : ℂ) / 6 - 1 / 2 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h₂ : 0 < (2 : ℂ).re := by norm_num
  have hz := riemannZeta_two
  rw [riemannZeta_def_of_ne_zero two_ne_zero] at hz
  have hc : completedRiemannZeta 2 = (Real.pi : ℂ) / 6 := by
    rw [(div_eq_iff (Complex.Gammaℝ_ne_zero_of_re_pos h₂)).mp hz,
      Complex.Gammaℝ_def, neg_div, div_self two_ne_zero, Complex.cpow_neg_one,
      Complex.Gamma_one]
    field_simp
    <;> ring
  rw [completedRiemannZeta_eq, show (1 : ℂ) - 2 = -1 by ring,
    div_neg, div_one] at hc
  linear_combination hc

theorem completed₀_unit_bound {s : ℂ} (h₀ : 0 ≤ s.re) (h₁ : s.re ≤ 1) :
    ‖completedRiemannZeta₀ s‖ ≤ 1 := by
  have h := completed₀_strip_bound s 2 (by linarith) (by linarith)
  norm_num [completed₀_two, Complex.div_ofNat_re] at h
  linarith [Real.pi_lt_four]

theorem xi_unit_lower {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    3 / 8 ≤ (xi (x : ℂ)).re := by
  have hb : (completedRiemannZeta₀ (x : ℂ)).re ≤ 1 :=
    (Complex.re_le_norm _).trans (completed₀_unit_bound h₀ h₁)
  have hsign : x * (x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h₀ (by linarith)
  have hprod := mul_le_mul_of_nonpos_left hb hsign
  simp only [xi, Complex.div_ofNat_re, Complex.add_re, Complex.one_re,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    mul_zero, zero_add, sub_zero, add_zero]
  nlinarith [sq_nonneg (x - 1 / 2)]

private theorem xi_real_right_pos {x : ℝ} (hx : 1 ≤ x) : 0 < (xi (x : ℂ)).re := by
  let f : ℝ → ℝ := fun t => (xi (t : ℂ)).re
  have hf : Continuous f :=
    Complex.continuous_re.comp (xi_differentiable.continuous.comp Complex.continuous_ofReal)
  have h₁ : 0 ≤ f 1 := by norm_num [f]
  by_contra! h
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hx hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f x) (f 1) from ⟨h, h₁⟩)
  have hzero : xi (t : ℂ) = 0 := by
    change (xi (t : ℂ)).re = 0 at he
    exact (xi_real t).trans (by rw [he, Complex.ofReal_zero])
  exact xi_ne_zero_of_one_le_re (s := (t : ℂ)) ht.1 hzero

theorem xi_real_pos (x : ℝ) : 0 < (xi (x : ℂ)).re := by
  rcases le_total x 0 with h | h
  · have hp := xi_real_right_pos (x := 1 - x) (by linarith)
    rwa [Complex.ofReal_sub, Complex.ofReal_one, xi_one_sub] at hp
  rcases le_total x 1 with h₁ | h₁
  · exact lt_of_lt_of_le (by norm_num) (xi_unit_lower h h₁)
  · exact xi_real_right_pos h₁

theorem xi_real_nonzero (x : ℝ) : xi (x : ℂ) ≠ 0 := by
  intro h
  have hp := xi_real_pos x
  rw [h, Complex.zero_re] at hp
  exact lt_irrefl _ hp

theorem xi_half_pos : 0 < (xi half).re := by
  simpa [half] using xi_real_pos (1 / 2)

theorem xi_half_ne : xi half ≠ 0 := Complex.ne_zero_of_re_pos xi_half_pos

theorem xi_finiteBands : FiniteBands xi := xi_band_finite

/-- Complex growth reduces to the real endpoint of a symmetric strip. -/
theorem xi_strip_majorant (s : ℂ) (R : ℝ)
    (hl : 1 - R ≤ s.re) (hu : s.re ≤ R) :
    ‖xi s‖ ≤ (1 + ‖s‖ * ‖s - 1‖ * (2 * (completedRiemannZeta₀ (R : ℂ)).re)) / 2 := by
  rw [xi, norm_div]
  have h₂ : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h₂]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, norm_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (completed₀_strip_bound s R hl hu)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- The real endpoint controls the centered maximum up to an absolute factor.
Thus no supplementary off-axis growth hypothesis is needed. -/
theorem xi_circle_sandwich {r : ℝ} (hr : 2 ≤ r) :
    (xi ((1/2 + r : ℝ) : ℂ)).re ≤ maxCircle xi r ∧
      maxCircle xi r ≤ 4 * (xi ((1/2 + r : ℝ) : ℂ)).re := by
  let R : ℝ := 1/2 + r
  let L : ℝ := (completedRiemannZeta₀ (R : ℂ)).re
  have hR : 2 ≤ R := by unfold R; linarith
  have hL : 0 ≤ L := by
    have h := completed₀_strip_bound (R : ℂ) R
      (by rw [Complex.ofReal_re]; linarith) (by rw [Complex.ofReal_re])
    unfold L
    linarith [norm_nonneg (completedRiemannZeta₀ (R : ℂ))]
  have hv : (xi (R : ℂ)).re = (1 + R * (R - 1) * L) / 2 := by
    simp [xi, L, Complex.div_ofNat_re, Complex.mul_re, Complex.mul_im]
  let Y : Set ℝ := (fun z : ℂ => ‖xi z‖) '' Metric.sphere half r
  have hmem : ‖xi (R : ℂ)‖ ∈ Y := by
    refine ⟨(R : ℂ), ?_, rfl⟩
    have he : (R : ℂ) - half = (r : ℂ) := by
      unfold R half
      push_cast
      ring
    rw [Metric.mem_sphere, dist_eq_norm, he, Complex.norm_of_nonneg (by linarith : 0 ≤ r)]
  have hbound : ∀ y ∈ Y, y ≤ 4 * (xi (R : ℂ)).re := by
    rintro _ ⟨s, hs, rfl⟩
    have hdist : ‖s - half‖ = r := by
      simpa only [Metric.mem_sphere, dist_eq_norm] using hs
    have hh : ‖half‖ = 1/2 := by norm_num [half, norm_div]
    have hrx := Complex.abs_re_le_norm (s - half)
    rw [hdist, Complex.sub_re, show half.re = 1/2 by norm_num [half]] at hrx
    obtain ⟨hl, hu⟩ := abs_le.mp hrx
    have h₁ : ‖s‖ ≤ R := by
      have h := norm_add_le (s - half) half
      rw [sub_add_cancel, hdist, hh] at h
      unfold R
      linarith
    have h₂ : ‖s - 1‖ ≤ R := by
      have h := norm_sub_le (s - half) half
      rw [show s - half - half = s - 1 by unfold half; ring, hdist, hh] at h
      unfold R
      linarith
    refine (xi_strip_majorant s R (by unfold R; linarith) (by unfold R; linarith)).trans ?_
    have hm : ‖s‖ * ‖s - 1‖ ≤ 2 * (R * (R - 1)) :=
      (mul_le_mul h₁ h₂ (norm_nonneg _) (by linarith)).trans (by nlinarith)
    rw [hv]
    change (1 + ‖s‖ * ‖s - 1‖ * (2 * L)) / 2 ≤ 4 * ((1 + R * (R - 1) * L) / 2)
    linarith [mul_le_mul_of_nonneg_right hm hL]
  exact ⟨(Complex.re_le_norm _).trans (le_csSup ⟨_, hbound⟩ hmem),
    csSup_le ⟨_, hmem⟩ hbound⟩

/-- The real-axis estimate proved in Growth using the gamma recurrence
and the positive Dirichlet series. -/
def XiRayGrowth : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
    |Real.log (xi ((1/2 + r : ℝ) : ℂ)).re - r / 2 * Real.log r| ≤ C * r

theorem xi_circle_growth (hg : XiRayGrowth) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      |Real.log (maxCircle xi r) - r / 2 * Real.log r| ≤ C * r := by
  obtain ⟨C, hC, hc⟩ := hg
  have h₄ : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨C + Real.log 4, add_pos hC h₄, ?_⟩
  filter_upwards [hc, eventually_ge_atTop (2 : ℝ)] with r h hr
  obtain ⟨hl, hu⟩ := xi_circle_sandwich hr
  have hp := xi_real_pos (1/2 + r)
  have ha := Real.log_le_log hp hl
  have hb := Real.log_le_log (hp.trans_le hl) hu
  rw [Real.log_mul (by norm_num) hp.ne'] at hb
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  have hc' : Real.log 4 ≤ Real.log 4 * r :=
    le_mul_of_one_le_right h₄.le (by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ## Paired factorization

OPEN: the general analytic input is the Hadamard factorization with an
affine exponential remainder, including the summability of the nonzero
paired divisor. The following reduction removes that remainder by symmetry.
It works for finite and empty root types and allows a central zero.
-/

/-- A single index denotes one pair of opposite noncentral roots. -/
def pairedFactors {ι : Type*} (w : ι → ℂ) (z : ℂ) : ℂ :=
  ∏' i, (1 - z^2 / (w i)^2)

theorem pairedFactors_neg {ι : Type*} (w : ι → ℂ) (z : ℂ) :
    pairedFactors w (-z) = pairedFactors w z := by
  simp only [pairedFactors, neg_sq]

/-- An explicit conditional interface for the part of BX02 preceding
the cancellation of the affine exponential. Occurrences are counted by
the union of the two opposite fibers. -/
def AffinePairedExpansion {ι : Type*} (f : Fn) (w : ι → ℂ)
    (k : ℕ) (C : ℂ) : Prop :=
  C ≠ 0 ∧ analyticOrderNatAt f half = 2 * k ∧
  (∀ i, w i ≠ 0) ∧
  (∀ z : ℂ, z ≠ 0 →
    {i | w i = z ∨ w i = -z}.Finite ∧
    {i | w i = z ∨ w i = -z}.ncard = analyticOrderNatAt f (half + z)) ∧
  Summable (fun i => (‖w i‖ ^ 2)⁻¹) ∧
  ∃ c : ℂ, ∀ z : ℂ,
    f (half + z) = C * z ^ (2 * k) * pairedFactors w z * Complex.exp (c * z)

theorem affine_exp_cancel (f P : Fn) (c : ℂ)
    (hc : Continuous f) (hn : f ≠ 0) (he : ∀ z, f (1 - z) = f z)
    (hp : ∀ z, P (-z) = P z)
    (h : ∀ z : ℂ, f (half + z) = P z * Complex.exp (c * z)) : c = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! hz
    exact hn (funext hz)
  have hcont : Continuous (fun z : ℂ => f (half + z)) :=
    hc.comp (continuous_const.add continuous_id)
  have hne : ∀ᶠ z : ℂ in 𝓝 (x - half), f (half + z) ≠ 0 :=
    hcont.continuousAt.eventually_ne (by
      change f (half + (x - half)) ≠ 0
      rwa [show half + (x - half) = x by ring])
  have hev : (fun z : ℂ => Complex.exp (c * z)) =ᶠ[𝓝 (x - half)]
      (fun z : ℂ => Complex.exp (c * (-z))) := by
    filter_upwards [hne] with z hz
    have hpz : P z ≠ 0 := by
      intro heq
      exact hz (by rw [h, heq, zero_mul])
    apply mul_left_cancel₀ hpz
    have ee : f (half + z) = f (half + -z) := by
      rw [show half + -z = 1 - (half + z) by unfold half; ring, he]
    rw [h z, h (-z), hp] at ee
    exact ee
  have ha : AnalyticOnNhd ℂ (fun z : ℂ => Complex.exp (c * z)) univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr (by fun_prop)
  have hb : AnalyticOnNhd ℂ (fun z : ℂ => Complex.exp (c * (-z))) univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr (by fun_prop)
  by_contra hcz
  have ht : Complex.exp (c * c⁻¹) = Complex.exp (c * -c⁻¹) :=
    congrFun (ha.eq_of_eventuallyEq hb hev) c⁻¹
  rw [mul_neg, mul_inv_cancel₀ hcz] at ht
  have hr : Real.exp 1 = Real.exp (-1) := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_exp, Complex.ofReal_one, Complex.ofReal_neg] using ht
  exact (by norm_num : (1 : ℝ) ≠ -1) (Real.exp_injective hr)

/-- BX02 after the explicit affine factorization input. -/
theorem centered_product {ι : Type*} {f : Fn} {w : ι → ℂ} {k : ℕ} {C : ℂ}
    (hc : Continuous f) (hn : f ≠ 0) (he : ∀ z, f (1 - z) = f z)
    (hf : AffinePairedExpansion f w k C) (z : ℂ) :
    f (half + z) = C * z ^ (2 * k) * pairedFactors w z := by
  obtain ⟨_, _, _, _, _, c, h⟩ := hf
  have ha := affine_exp_cancel f (fun u => C * u ^ (2 * k) * pairedFactors w u)
    c hc hn he (by intro u; simp only [pow_mul, neg_sq, pairedFactors_neg]) h
  simpa only [ha, zero_mul, Complex.exp_zero, mul_one] using h z

theorem xi_centered_product {ι : Type*} {w : ι → ℂ} {k : ℕ} {C : ℂ}
    (hf : AffinePairedExpansion xi w k C) (z : ℂ) :
    xi (half + z) = xi half * pairedFactors w z := by
  have h := centered_product xi_differentiable.continuous xi_ne_zero xi_one_sub hf
  have hk : k = 0 := by
    by_contra hk
    have h₂ : 2 * k ≠ 0 := Nat.mul_ne_zero (by decide) hk
    exact xi_half_ne (by simpa only [add_zero, zero_pow h₂, mul_zero, zero_mul] using h 0)
  subst k
  have hC : xi half = C := by simpa [pairedFactors] using h 0
  simpa only [hC, mul_zero, pow_zero, mul_one] using h z

/-! ## BX03. From squared moduli to ordinates and the vanishing comparison sum -/

/-- The horizontal displacement is bounded and the ordinates escape.
This transfers reciprocal summability without an asymptotic zero count. -/
theorem ordinate_summable {g δ : ℕ → ℝ}
    (hδ : ∀ n, |δ n| ≤ 1 / 2) (hg : Tendsto g atTop atTop)
    (hs : Summable (fun n => ((g n)^2 + (δ n)^2)⁻¹)) :
    Summable (fun n => ((g n)^2)⁻¹) := by
  refine Summable.of_norm_bounded_eventually_nat (hs.mul_left (2 : ℝ)) ?_
  filter_upwards [hg.eventually (eventually_ge_atTop (1 : ℝ))] with n hn
  have hpos : 0 < (g n)^2 := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hn)
  have hd : (δ n)^2 ≤ (g n)^2 := by
    have ha : |δ n| ≤ g n := (hδ n).trans (by linarith)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hsum : 0 < (g n)^2 + (δ n)^2 := add_pos_of_pos_of_nonneg hpos (sq_nonneg _)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), ← one_div, ← one_div, ← mul_div_assoc]
  exact (div_le_div_iff₀ hpos hsum).mpr (by linarith)

/-- Tannery's theorem gives the limit needed for R05 independently of
the quantitative Jensen estimate. Each term is an occurrence. -/
theorem ordinate_comparison_limit {g : ℕ → ℝ}
    (hg : ∀ n, 0 < g n) (hs : Summable (fun n => ((g n)^2)⁻¹)) :
    Tendsto (fun r : ℝ => ∑' n, (r^2 + (g n)^2)⁻¹) atTop (𝓝 0) := by
  let f : ℝ → ℕ → ℝ := fun r n => (r^2 + (g n)^2)⁻¹
  have hp (n : ℕ) : Tendsto (fun r => f r n) atTop (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ => r^2 + (g n)^2) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [eventually_ge_atTop b, eventually_ge_atTop (1 : ℝ)] with r hr h₁
      nlinarith [sq_nonneg (g n)]
    exact ht.inv_tendsto_atTop
  have hb : ∀ᶠ r : ℝ in atTop, ∀ n, ‖f r n‖ ≤ ((g n)^2)⁻¹ := by
    refine Eventually.of_forall fun r n => ?_
    have hpos := sq_pos_of_pos (hg n)
    have hle : (g n)^2 ≤ r^2 + (g n)^2 := le_add_of_nonneg_left (sq_nonneg _)
    change ‖(r^2 + (g n)^2)⁻¹‖ ≤ ((g n)^2)⁻¹
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hpos.le.trans hle))]
    simpa only [one_div] using one_div_le_one_div_of_le hpos hle
  simpa only [f, tsum_zero] using
    (tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => (0 : ℝ)) hs hp hb)

end RiemannWetzel
end
