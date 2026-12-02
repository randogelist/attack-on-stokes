import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! Subtraction of the two regularized logarithmic-derivative expansions of a
single character. An index represents one zero occurrence, so repeated
ordinates keep their multiplicities. -/

namespace AHVR

/-- The point at height `τ` and signed horizontal distance `a` from the critical line. -/
noncomputable def chart (a τ : ℝ) : ℂ := ⟨1 / 2 + a, τ⟩

/-- A regularized divisor expansion in the two open half-planes. The constant
and the regularizing summand are the same at every evaluation point. -/
def HasRegularizedExpansion {ι : Type*} (D : ℂ → ℂ) (γ : ι → ℝ) : Prop :=
  ∃ (b : ℂ) (r : ι → ℂ), ∀ (τ a : ℝ), a ≠ 0 →
    HasSum (fun i => (chart a τ - chart 0 (γ i))⁻¹ + r i)
      (D (chart a τ) - b)

/-- The real part of the simple-pole response in these coordinates. -/
theorem chart_inverse_realPart (a τ t : ℝ) :
    ((chart a τ - chart 0 t)⁻¹).re = a / ((τ - t) ^ 2 + a ^ 2) := by
  have hre : (chart a τ - chart 0 t).re = a := by
    change (1 / 2 + a) - (1 / 2 + 0) = a
    ring
  have him : (chart a τ - chart 0 t).im = τ - t := rfl
  rw [Complex.inv_re, Complex.normSq_apply, hre, him]
  rw [show a * a + (τ - t) * (τ - t) = (τ - t) ^ 2 + a ^ 2 by ring]

/-- The constant term and point-independent regularization cancel on
subtracting the two reflected expansions. Positive and negative ordinates
need not be paired. -/
theorem poisson_hasSum_of_regularizedExpansion {ι : Type*}
    {D : ℂ → ℂ} {γ : ι → ℝ} (hexp : HasRegularizedExpansion D γ)
    (hreflect : ∀ (τ a : ℝ), 0 < a →
      (D (chart (-a) τ)).re = -(D (chart a τ)).re)
    (τ a : ℝ) (ha : 0 < a) :
    HasSum (fun i => a / ((τ - γ i) ^ 2 + a ^ 2)) (D (chart a τ)).re := by
  obtain ⟨b, r, h⟩ := hexp
  have hp := h τ a ha.ne'
  have hm := h τ (-a) (neg_ne_zero.mpr ha.ne')
  have hs := (Complex.hasSum_re (hp.sub hm)).div_const 2
  have htotal : ((D (chart a τ) - b) - (D (chart (-a) τ) - b)).re / 2 =
      (D (chart a τ)).re := by
    simp only [Complex.sub_re, hreflect τ a ha]
    ring
  rw [htotal] at hs
  apply hs.congr_fun
  intro i
  simp only [Complex.sub_re, Complex.add_re, chart_inverse_realPart,
    show (-a) ^ 2 = a ^ 2 by ring, neg_div]
  ring

theorem poisson_tsum_of_regularizedExpansion {ι : Type*}
    {D : ℂ → ℂ} {γ : ι → ℝ} (hexp : HasRegularizedExpansion D γ)
    (hreflect : ∀ (τ a : ℝ), 0 < a →
      (D (chart (-a) τ)).re = -(D (chart a τ)).re)
    (τ a : ℝ) (ha : 0 < a) :
    (D (chart a τ)).re = ∑' i, a / ((τ - γ i) ^ 2 + a ^ 2) :=
  (poisson_hasSum_of_regularizedExpansion hexp hreflect τ a ha).tsum_eq.symm

end AHVR
