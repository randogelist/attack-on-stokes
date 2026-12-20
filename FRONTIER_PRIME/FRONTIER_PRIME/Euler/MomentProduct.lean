import FRONTIER_PRIME.Euler.MomentLaw

/-! Products of exponential moments are moments of the sum of the two
coordinates. A point mass supplies the exponential factor. -/

namespace FrontierPrime.Expanded
open MeasureTheory
set_option autoImplicit false

theorem MomentLaw.mul {f g : ℝ → ℂ} (hf : MomentLaw f) (hg : MomentLaw g) :
    MomentLaw (fun x => f x * g x) := by
  obtain ⟨μ, hμ, hf⟩ := hf
  obtain ⟨ν, hν, hg⟩ := hg
  letI : SFinite μ := hμ
  letI : SFinite ν := hν
  let add := fun p : ℝ × ℝ => p.1 + p.2
  refine ⟨(μ.prod ν).map add, inferInstance, ?_⟩
  intro x hx
  obtain ⟨hfi, hfv⟩ := hf x hx
  obtain ⟨hgi, hgv⟩ := hg x hx
  let k := fun t : ℝ => Real.exp (x * t)
  have ha : AEMeasurable add (μ.prod ν) := by unfold add; fun_prop
  have hk : AEStronglyMeasurable k ((μ.prod ν).map add) := by unfold k; fun_prop
  have hsplit : k ∘ add = fun p : ℝ × ℝ => k p.1 * k p.2 := by
    funext p
    simp only [Function.comp_apply, k, add, mul_add, Real.exp_add]
  constructor
  · refine (integrable_map_measure hk ha).mpr ?_
    rw [hsplit]
    exact hfi.mul_prod hgi
  · have hi : (∫ t, k t ∂(μ.prod ν).map add) =
        (∫ t, k t ∂μ) * (∫ t, k t ∂ν) := by
      rw [integral_map ha hk]
      change (∫ p, (k ∘ add) p ∂μ.prod ν) = _
      rw [hsplit, integral_prod_mul k k]
    change ((∫ t, k t ∂(μ.prod ν).map add : ℝ) : ℂ) = f x * g x
    rw [hi, Complex.ofReal_mul]
    exact congrArg₂ (· * ·) hfv hgv

theorem exp_moments (a : ℝ) :
    MomentLaw (fun x : ℝ => Complex.exp ((x : ℂ) * (a : ℂ))) := by
  refine ⟨Measure.dirac a, inferInstance, ?_⟩
  intro x _
  refine ⟨integrable_dirac (by simp), ?_⟩
  rw [integral_dirac, Complex.ofReal_exp, Complex.ofReal_mul]

theorem MomentLaw.pow {f : ℝ → ℂ} (hf : MomentLaw f) (n : ℕ) :
    MomentLaw (fun x => f x ^ n) := by
  induction n with
  | zero =>
    simpa only [pow_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero] using exp_moments 0
  | succ n ih =>
    simpa only [pow_succ] using ih.mul hf

end FrontierPrime.Expanded
