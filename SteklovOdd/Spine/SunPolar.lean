import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Polarization of a signed density. The strict kernel gap need only hold
almost everywhere on the product space. The final potential comparison
uses a single fixed test point, so it requires no uniform exceptional set. -/

namespace SteklovOdd

open Filter MeasureTheory

/-- Twice the gain in the four paired terms after sorting along one diameter.
Here k is the within-side kernel, l is the opposite-side kernel. -/
theorem sunPolar_sort (k l a b c d : ℝ) :
    2 * ((k * (max a b * max c d + min a b * min c d) +
          l * (max a b * min c d + min a b * max c d)) -
         (k * (a*c + b*d) + l * (a*d + b*c))) =
      (k-l) * (|a-b| * |c-d| - (a-b)*(c-d)) := by
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab, min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    rcases le_total c d with hcd | hcd
    · rw [max_eq_right hcd, min_eq_left hcd, abs_of_nonpos (sub_nonpos.mpr hcd)]
      ring
    · rw [max_eq_left hcd, min_eq_right hcd, abs_of_nonneg (sub_nonneg.mpr hcd)]
      ring
  · rw [max_eq_left hab, min_eq_right hab, abs_of_nonneg (sub_nonneg.mpr hab)]
    rcases le_total c d with hcd | hcd
    · rw [max_eq_right hcd, min_eq_left hcd, abs_of_nonpos (sub_nonpos.mpr hcd)]
      ring
    · rw [max_eq_left hcd, min_eq_right hcd, abs_of_nonneg (sub_nonneg.mpr hcd)]
      ring

variable {X : Type*}

/-- K is the difference of the two kernels and Δ the difference of the
two paired values. -/
noncomputable def sunPolarGap (K : X → X → ℝ) (Δ : X → ℝ) (p : X × X) : ℝ :=
  K p.1 p.2 * (|Δ p.1| * |Δ p.2| - Δ p.1 * Δ p.2)

variable [MeasurableSpace X] {μ : Measure X} {Δ : X → ℝ}

/-- If an admissible sorting cannot improve the energy, then the original
density was ordered almost everywhere in one direction on the semicircle. -/
theorem sunPolar_constant_sign [SFinite μ] {K : X → X → ℝ}
    (hk : ∀ᵐ p ∂μ.prod μ, 0 < K p.1 p.2)
    (hi : Integrable (sunPolarGap K Δ) (μ.prod μ))
    (hmax : (∫ p, sunPolarGap K Δ p ∂μ.prod μ) ≤ 0) :
    (∀ᵐ x ∂μ, 0 ≤ Δ x) ∨ (∀ᵐ x ∂μ, Δ x ≤ 0) := by
  have hn : ∀ᵐ p ∂μ.prod μ, 0 ≤ sunPolarGap K Δ p := by
    filter_upwards [hk] with p hp
    unfold sunPolarGap
    apply mul_nonneg hp.le
    apply sub_nonneg.mpr
    rw [← abs_mul]
    exact le_abs_self _
  have hz : (∫ p, sunPolarGap K Δ p ∂μ.prod μ) = 0 :=
    le_antisymm hmax (integral_nonneg_of_ae hn)
  have he : ∀ᵐ p ∂μ.prod μ, sunPolarGap K Δ p = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz
  have hs : ∀ᵐ p ∂μ.prod μ, 0 ≤ Δ p.1 * Δ p.2 := by
    filter_upwards [hk, he] with p hp hzero
    unfold sunPolarGap at hzero
    have hh := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hp.ne')
    exact (mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans_eq hh
  by_cases h : ∀ᵐ x ∂μ, 0 ≤ Δ x
  · exact Or.inl h
  right
  have hf : ∃ᶠ x in ae μ, Δ x < 0 := by
    intro ht
    exact h (ht.mono fun _ hx => le_of_not_gt hx)
  obtain ⟨x, hx, hr⟩ := (hf.and_eventually (Measure.ae_ae_of_ae_prod hs)).exists
  filter_upwards [hr] with y hy
  exact le_of_not_gt fun hpos => (mul_neg_of_neg_of_pos hx hpos).not_ge hy

private theorem sunPolar_weighted_pos {w : X → ℝ}
    (hΔ : ∀ᵐ x ∂μ, 0 ≤ Δ x) (hne : ¬ ∀ᵐ x ∂μ, Δ x = 0)
    (hw : ∀ᵐ x ∂μ, 0 < w x) (hi : Integrable (fun x => w x * Δ x) μ) :
    0 < ∫ x, w x * Δ x ∂μ := by
  have hn : ∀ᵐ x ∂μ, 0 ≤ w x * Δ x := by
    filter_upwards [hΔ, hw] with x hx hx'
    exact mul_nonneg hx'.le hx
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro h
  have hz : ∀ᵐ x ∂μ, w x * Δ x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hn hi).mp h.symm
  apply hne
  filter_upwards [hw, hz] with x hx he
  exact (mul_eq_zero.mp he).resolve_left hx.ne'

private theorem sunPolar_weighted_neg {w : X → ℝ}
    (hΔ : ∀ᵐ x ∂μ, Δ x ≤ 0) (hne : ¬ ∀ᵐ x ∂μ, Δ x = 0)
    (hw : ∀ᵐ x ∂μ, 0 < w x) (hi : Integrable (fun x => w x * Δ x) μ) :
    (∫ x, w x * Δ x ∂μ) < 0 := by
  have h₁ : ∀ᵐ x ∂μ, 0 ≤ -Δ x := hΔ.mono fun _ hx => neg_nonneg.mpr hx
  have h₂ : ¬ ∀ᵐ x ∂μ, -Δ x = 0 := fun h =>
    hne (h.mono fun _ hx => neg_eq_zero.mp hx)
  have h₃ : Integrable (fun x => w x * -Δ x) μ := by
    simp only [mul_neg]
    exact hi.neg
  have h := sunPolar_weighted_pos (Δ := fun x => -Δ x) h₁ h₂ hw h₃
  simpa only [mul_neg, integral_neg, neg_pos] using h

/-- Positive moment and potential weights give the same strict sign.
In the zero case the paired values themselves agree almost everywhere. -/
theorem sunPolar_orientation {w v : X → ℝ}
    (hs : (∀ᵐ x ∂μ, 0 ≤ Δ x) ∨ (∀ᵐ x ∂μ, Δ x ≤ 0))
    (hw : ∀ᵐ x ∂μ, 0 < w x) (hv : ∀ᵐ x ∂μ, 0 < v x)
    (hi : Integrable (fun x => w x * Δ x) μ)
    (hj : Integrable (fun x => v x * Δ x) μ) :
    (0 < (∫ x, w x * Δ x ∂μ) ∧ 0 < (∫ x, v x * Δ x ∂μ)) ∨
    ((∀ᵐ x ∂μ, Δ x = 0) ∧ (∫ x, w x * Δ x ∂μ) = 0 ∧ (∫ x, v x * Δ x ∂μ) = 0) ∨
    ((∫ x, w x * Δ x ∂μ) < 0 ∧ (∫ x, v x * Δ x ∂μ) < 0) := by
  by_cases hz : ∀ᵐ x ∂μ, Δ x = 0
  · have he (f : X → ℝ) : (∫ x, f x * Δ x ∂μ) = 0 := by
      have hh : (fun x => f x * Δ x) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
        filter_upwards [hz] with x hx
        rw [hx, mul_zero]
      exact (integral_congr_ae hh).trans (integral_zero _ _)
    exact Or.inr (Or.inl ⟨hz, he w, he v⟩)
  rcases hs with hp | hn
  · exact Or.inl ⟨sunPolar_weighted_pos hp hz hw hi, sunPolar_weighted_pos hp hz hv hj⟩
  · exact Or.inr (Or.inr ⟨sunPolar_weighted_neg hn hz hw hi, sunPolar_weighted_neg hn hz hv hj⟩)

#print axioms sunPolar_sort
#print axioms sunPolar_constant_sign
#print axioms sunPolar_orientation

end SteklovOdd
