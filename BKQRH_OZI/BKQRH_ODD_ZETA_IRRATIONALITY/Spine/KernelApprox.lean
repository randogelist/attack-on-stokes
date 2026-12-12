import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.KernelCircle

/-!
# Uniform approximation with the exact constant term

Approximate the circle kernel in the uniform norm, then replace the
constant Fourier mode by the integral of the kernel. Normalized Haar
measure bounds the cost of this replacement by the initial error.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace BKQ

local instance kernelApproxPeriodPos : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private theorem integrable_on_circle (f : C(AddCircle (1 : ℝ), ℂ)) :
    Integrable f AddCircle.haarAddCircle :=
  (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
    (ae_of_all _ fun x => f.norm_coe_le_norm x)

private theorem fourier_at_real (l : ℤ) (x : ℝ) :
    fourier l (x : AddCircle (1 : ℝ)) = phaseChar l x := by
  rw [fourier_coe_apply]
  unfold phaseChar
  congr 1
  push_cast
  ring

private theorem nonzero_mode_mean (l : ℤ) (hl : l ≠ 0) :
    (∫ x : AddCircle (1 : ℝ), fourier l x ∂AddCircle.haarAddCircle) = 0 :=
  integral_eq_zero_of_add_right_eq_neg
    (μ := AddCircle.haarAddCircle) (f := ⇑(fourier (T := (1 : ℝ)) l))
    (fourier_add_half_inv_index hl (show (0 : ℝ) < 1 from zero_lt_one))

/-- Subtracting the mean erases exactly the mode with index zero. -/
private theorem center_polynomial (S : Finset ℤ) (a : ℤ → ℂ)
    (x : AddCircle (1 : ℝ)) :
    (∑ l ∈ S, a l * fourier l x) -
        (∫ y : AddCircle (1 : ℝ), ∑ l ∈ S, a l * fourier l y ∂AddCircle.haarAddCircle) =
      ∑ l ∈ S.erase 0, a l * fourier l x := by
  have hi : ∀ l ∈ S, Integrable
      (fun y : AddCircle (1 : ℝ) => a l * fourier l y) AddCircle.haarAddCircle :=
    fun l _ => (integrable_on_circle (fourier l)).const_mul (a l)
  rw [integral_finsetSum S (f := fun l (y : AddCircle (1 : ℝ)) => a l * fourier l y) hi,
      ← Finset.sum_sub_distrib]
  let c : ℤ → ℂ := fun l => a l * fourier l x -
    (∫ y : AddCircle (1 : ℝ), a l * fourier l y ∂AddCircle.haarAddCircle)
  change (∑ l ∈ S, c l) = _
  have hc : c 0 = 0 := by
    simp only [c, fourier_zero, mul_one, integral_const, probReal_univ, one_smul, sub_self]
  calc
    _ = ∑ l ∈ S.erase 0, c l := by
      symm
      refine Finset.sum_subset (Finset.erase_subset _ _) ?_
      intro l hl hnot
      have heq : l = 0 := by
        by_contra h
        exact hnot (Finset.mem_erase.mpr ⟨h, hl⟩)
      rw [heq]
      exact hc
    _ = _ := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hne := (Finset.mem_erase.mp hl).1
      dsimp only [c]
      rw [integral_const_mul, nonzero_mode_mean l hne, mul_zero, sub_zero]

/-- Fourier density in the sup norm, with a concrete finite set of indices. -/
private theorem circle_approx (f : C(AddCircle (1 : ℝ), ℂ))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ (g : C(AddCircle (1 : ℝ), ℂ)) (S : Finset ℤ) (a : ℤ → ℂ),
      (∀ x, g x = ∑ l ∈ S, a l * fourier l x) ∧
      ∀ x, ‖f x - g x‖ ≤ δ := by
  have hm : f ∈ closure
      (↑(Submodule.span ℂ (Set.range (@fourier (1 : ℝ)))) :
        Set C(AddCircle (1 : ℝ), ℂ)) := by
    change f ∈ (Submodule.span ℂ (Set.range (@fourier (1 : ℝ)))).topologicalClosure
    rw [span_fourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp hm δ hd
  change g ∈ Submodule.span ℂ (Set.range (@fourier (1 : ℝ))) at hg
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  change (∑ l ∈ a.support, a l • fourier (T := (1 : ℝ)) l) = g at ha
  refine ⟨g, a.support, (fun l => a l), ?_, ?_⟩
  · intro x
    rw [← ha, ContinuousMap.sum_apply]
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
  · intro x
    rw [dist_eq_norm] at hdist
    exact ((f - g).norm_coe_le_norm x).trans hdist.le

theorem kernel_approx (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ (S : Finset ℤ) (a : ℤ → ℂ), (∀ l ∈ S, l ≠ 0) ∧
      ∀ x : ℝ, ‖(pairKernel n x : ℂ) -
        (1 / ((n : ℂ) + 1) + ∑ l ∈ S, a l * phaseChar l x)‖ ≤ ε := by
  obtain ⟨g, S, a, hg, herr⟩ := circle_approx (circleKernel n) (half_pos he)
  have hmean : ‖1 / ((n : ℂ) + 1) -
      (∫ t, g t ∂AddCircle.haarAddCircle)‖ ≤ ε / 2 := by
    rw [← circleKernel_mean n,
        ← integral_sub (integrable_on_circle (circleKernel n)) (integrable_on_circle g)]
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := AddCircle.haarAddCircle)
        (f := fun t => circleKernel n t - g t) (C := ε / 2) (ae_of_all _ herr))
  refine ⟨S.erase 0, a, fun l hl => (Finset.mem_erase.mp hl).1, ?_⟩
  intro x
  have hcenter : g (x : AddCircle (1 : ℝ)) - (∫ t, g t ∂AddCircle.haarAddCircle) =
      ∑ l ∈ S.erase 0, a l * phaseChar l x := by
    have hfun : (⇑g) = fun t => ∑ l ∈ S, a l * fourier l t := funext hg
    rw [hfun]
    simpa only [fourier_at_real] using center_polynomial S a (x : AddCircle (1 : ℝ))
  rw [← circleKernel_apply n x, ← hcenter]
  let t : AddCircle (1 : ℝ) := x
  change ‖circleKernel n t -
    (1 / ((n : ℂ) + 1) + (g t - (∫ y, g y ∂AddCircle.haarAddCircle)))‖ ≤ ε
  have hid : circleKernel n t -
      (1 / ((n : ℂ) + 1) + (g t - (∫ y, g y ∂AddCircle.haarAddCircle))) =
      (circleKernel n t - g t) -
        (1 / ((n : ℂ) + 1) - (∫ y, g y ∂AddCircle.haarAddCircle)) := by abel
  rw [hid]
  exact (norm_sub_le _ _).trans ((add_le_add (herr t) hmean).trans_eq (add_halves ε))

end BKQ

end
