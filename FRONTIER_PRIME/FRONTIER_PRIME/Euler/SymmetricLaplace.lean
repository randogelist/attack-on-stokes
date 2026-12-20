import FRONTIER_PRIME.Expanded
import Mathlib.Probability.Moments.ComplexMGF

/-! A positive Laplace representation gives an entire symmetric function
whose norm on a disk is bounded by a single value on the real axis. -/

namespace FrontierPrime.Expanded
open MeasureTheory ProbabilityTheory Filter
set_option autoImplicit false

noncomputable def symLaplace (μ : Measure ℝ) (a : ℝ) (s : ℂ) : ℂ :=
  a + s * (s - 1) * ∫ t : ℝ,
    (Complex.exp (s * (t : ℂ)) + Complex.exp ((1 - s) * (t : ℂ))) ∂μ

private theorem pair_exp_bound {x b t : ℝ} (hx : 1 - b ≤ x) (hxb : x ≤ b) (ht : 0 ≤ t) :
    Real.exp (x * t) + Real.exp ((1 - x) * t) ≤
      Real.exp (b * t) + Real.exp ((1 - b) * t) := by
  have h₁ : 0 ≤ Real.exp ((b - x) * t) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr hxb) ht))
  have h₂ : 0 ≤ Real.exp (x * t) - Real.exp ((1 - b) * t) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx ht))
  have h := mul_nonneg h₁ h₂
  rw [sub_mul, one_mul, mul_sub, ← Real.exp_add, ← Real.exp_add,
    show (b - x) * t + x * t = b * t by ring,
    show (b - x) * t + (1 - b) * t = (1 - x) * t by ring] at h
  linarith only [h]

private theorem pair_mgf_bound (μ : Measure ℝ) (ht : ∀ᵐ t : ℝ ∂μ, 0 ≤ t)
    (hi : ∀ x : ℝ, Integrable (fun t : ℝ => Real.exp (x * t)) μ)
    {x b : ℝ} (hx : 1 - b ≤ x) (hxb : x ≤ b) :
    mgf id μ x + mgf id μ (1 - x) ≤ mgf id μ b + mgf id μ (1 - b) := by
  simp only [mgf, id_eq]
  rw [← integral_add (hi x) (hi (1 - x)), ← integral_add (hi b) (hi (1 - b))]
  refine integral_mono_ae ((hi x).add (hi (1 - x))) ((hi b).add (hi (1 - b))) ?_
  filter_upwards [ht] with t ht'
  exact pair_exp_bound hx hxb ht'

private theorem laplace_disk (μ : Measure ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (ht : ∀ᵐ t : ℝ ∂μ, 0 ≤ t)
    (hi : ∀ x : ℝ, Integrable (fun t : ℝ => Real.exp (x * t)) μ)
    {s : ℂ} (hs : ‖s‖ + 2 ≤ b) :
    ‖(a : ℂ) + s * (s - 1) * (complexMGF id μ s + complexMGF id μ (1 - s))‖ ≤
      ‖(a : ℂ) + (b : ℂ) * ((b : ℂ) - 1) *
        (complexMGF id μ (b : ℂ) + complexMGF id μ (1 - (b : ℂ)))‖ := by
  have hb : 1 ≤ b := by linarith [norm_nonneg s]
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hb1 := sub_nonneg.mpr hb
  have hprod : ‖s * (s - 1)‖ ≤ b * (b - 1) := by
    rw [norm_mul]
    have h := norm_sub_le s (1 : ℂ)
    rw [norm_one] at h
    exact mul_le_mul (by linarith) (by linarith) (norm_nonneg _) hb0
  have hmgf : ‖complexMGF id μ s + complexMGF id μ (1 - s)‖ ≤
      mgf id μ b + mgf id μ (1 - b) := by
    have hnorm (z : ℂ) : ‖complexMGF id μ z‖ ≤ mgf id μ z.re := norm_complexMGF_le_mgf
    refine (norm_add_le _ _).trans ((add_le_add (hnorm s) (hnorm (1 - s))).trans ?_)
    rw [Complex.sub_re, Complex.one_re]
    have hre := abs_le.mp (Complex.abs_re_le_norm s)
    exact pair_mgf_bound μ ht hi (by linarith [hre.1]) (by linarith [hre.2])
  have hpos : 0 ≤ a + b * (b - 1) * (mgf id μ b + mgf id μ (1 - b)) :=
    add_nonneg ha (mul_nonneg (mul_nonneg hb0 hb1) (add_nonneg mgf_nonneg mgf_nonneg))
  calc
    _ ≤ a + b * (b - 1) * (mgf id μ b + mgf id μ (1 - b)) := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_of_nonneg ha, norm_mul]
      exact add_le_add le_rfl (mul_le_mul hprod hmgf (norm_nonneg _) (mul_nonneg hb0 hb1))
    _ = _ := by
      rw [show 1 - (b : ℂ) = ((1 - b : ℝ) : ℂ) by simp,
        complexMGF_ofReal b, complexMGF_ofReal (1 - b)]
      exact (Complex.norm_of_nonneg hpos).symm.trans (by
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one])

theorem symLaplace_spec (μ : Measure ℝ) (a : ℝ) (ha : 0 ≤ a)
    (ht : ∀ᵐ t : ℝ ∂μ, 0 ≤ t)
    (hi : ∀ x : ℝ, 2 ≤ x → Integrable (fun t : ℝ => Real.exp (x * t)) μ) :
    Differentiable ℂ (symLaplace μ a) ∧
      (∀ s : ℂ, symLaplace μ a (1 - s) = symLaplace μ a s) ∧
      ∀ R : ℝ, 4 ≤ R → ∀ s : ℂ, ‖s‖ ≤ R →
        ‖symLaplace μ a s‖ ≤ ‖symLaplace μ a ((R + 2 : ℝ) : ℂ)‖ := by
  have hall (x : ℝ) : Integrable (fun t : ℝ => Real.exp (x * t)) μ := by
    refine (hi (max 2 x) (le_max_left _ _)).mono' (by fun_prop) ?_
    filter_upwards [ht] with t ht'
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) ht')
  have hfull : integrableExpSet (id : ℝ → ℝ) μ = Set.univ :=
    Set.eq_univ_of_forall (fun x => hall x)
  have hmem (z : ℂ) : z.re ∈ interior (integrableExpSet (id : ℝ → ℝ) μ) := by
    simp [hfull]
  have hc (z : ℂ) : Integrable (fun t : ℝ => Complex.exp (z * (t : ℂ))) μ :=
    integrable_cexp_mul_of_re_mem_interior_integrableExpSet (z := z) (hmem z)
  have hd : Differentiable ℂ (complexMGF (id : ℝ → ℝ) μ) :=
    fun z => (hasDerivAt_complexMGF (z := z) (hmem z)).differentiableAt
  have he : symLaplace μ a = fun s : ℂ =>
      (a : ℂ) + s * (s - 1) * (complexMGF id μ s + complexMGF id μ (1 - s)) := by
    funext s
    simp only [symLaplace, complexMGF, id_eq, integral_add (hc s) (hc (1 - s))]
  rw [he]
  refine ⟨?_, ?_, ?_⟩
  · have href : Differentiable ℂ (fun s : ℂ => 1 - s) := by fun_prop
    have hpair := hd.add (hd.comp href)
    exact (differentiable_const (a : ℂ)).add
      ((show Differentiable ℂ (fun s : ℂ => s * (s - 1)) by fun_prop).mul hpair)
  · intro s
    dsimp only
    rw [sub_sub_cancel]
    ring
  · intro R _ s hs
    exact laplace_disk μ ha ht hall (by linarith : ‖s‖ + 2 ≤ R + 2)

end FrontierPrime.Expanded
