import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A quantitative lower bound on the boundary mass lost outside a set. -/

namespace SteklovOdd

open MeasureTheory

/-- If f = h + g, the missing mass of h forces a loss in the mass of f,
up to the full squared norm of the remainder g. -/
theorem mass_defect {Γ : Set ℝ} (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    {f h g : ℝ → ℝ} (hf : Continuous f) (hh : Continuous h) (hg : Continuous g)
    (he : ∀ x, f x = h x + g x) :
    2 * (∫ x in Γ, (f x) ^ 2) + (∫ x in (0 : ℝ)..2 * Real.pi, (h x) ^ 2) ≤
      2 * (∫ x in (0 : ℝ)..2 * Real.pi, (f x) ^ 2) + (∫ x in Γ, (h x) ^ 2) +
        2 * (∫ x in (0 : ℝ)..2 * Real.pi, (g x) ^ 2) := by
  let I := Set.Ico (0 : ℝ) (2 * Real.pi)
  let D (x : ℝ) := 2 * (f x) ^ 2 + 2 * (g x) ^ 2 - (h x) ^ 2
  have hn (x : ℝ) : 0 ≤ D x := by
    have e : D x = (h x + 2 * g x) ^ 2 := by
      unfold D
      rw [he x]
      ring
    rw [e]
    exact sq_nonneg _
  have cf : Continuous (fun x => 2 * (f x) ^ 2) := continuous_const.mul (hf.pow 2)
  have cg : Continuous (fun x => 2 * (g x) ^ 2) := continuous_const.mul (hg.pow 2)
  have ch : Continuous (fun x => (h x) ^ 2) := hh.pow 2
  have cs : Continuous (fun x => 2 * (f x) ^ 2 + 2 * (g x) ^ 2) := cf.add cg
  have cd : Continuous D := cs.sub ch
  have hi {u : ℝ → ℝ} (hu : Continuous u) : IntegrableOn u I volume :=
    hu.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hd (s : Set ℝ) (hs : s ⊆ I) :
      (∫ x in s, D x) =
        2 * (∫ x in s, (f x) ^ 2) + 2 * (∫ x in s, (g x) ^ 2) - (∫ x in s, (h x) ^ 2) := by
    unfold D
    rw [integral_sub ((hi cs).mono_set hs) ((hi ch).mono_set hs),
      integral_add ((hi cf).mono_set hs) ((hi cg).mono_set hs),
      integral_const_mul, integral_const_mul]
  have hw (u : ℝ → ℝ) : (∫ x in I, (u x) ^ 2) = ∫ x in (0 : ℝ)..2 * Real.pi, (u x) ^ 2 := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_Ico_eq_integral_Ioc]
  have hb : (∫ x in Γ, D x) ≤ ∫ x in I, D x :=
    setIntegral_mono_set (hi cd) (Filter.Eventually.of_forall hn)
      (Filter.Eventually.of_forall fun _ hx => hΓ hx)
  rw [hd Γ hΓ, hd I (fun _ hx => hx), hw f, hw g, hw h] at hb
  have hg0 : 0 ≤ ∫ x in Γ, (g x) ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  linarith only [hb, hg0]

end SteklovOdd
