import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A weighted trace estimate preserving the full first-mode contribution. -/

namespace SteklovOdd

open MeasureTheory

/-- For f = h + g, the auxiliary square (h + 3g)² controls the interaction
of h and g on Γ. Its integral only needs to be expanded on the full circle. -/
theorem sharp_mass_defect {Γ : Set ℝ} (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    {f h g : ℝ → ℝ} (hf : Continuous f) (hh : Continuous h) (hg : Continuous g)
    (he : ∀ x, f x = h x + g x) {c : ℝ} (hc : 0 < c) :
    9 * c * (∫ x in Γ, (f x) ^ 2) ≤
      (1 + 2 * c) * (2 * (∫ x in Γ, (h x) ^ 2) +
        c * (3 * (∫ x in (0 : ℝ)..2 * Real.pi, (f x) ^ 2) -
          2 * (∫ x in (0 : ℝ)..2 * Real.pi, (h x) ^ 2) +
          6 * (∫ x in (0 : ℝ)..2 * Real.pi, (g x) ^ 2))) := by
  let I := Set.Ico (0 : ℝ) (2 * Real.pi)
  let D (x : ℝ) := 3 * (f x) ^ 2 - 2 * (h x) ^ 2 + 6 * (g x) ^ 2
  have hd (x : ℝ) : D x = (h x + 3 * g x) ^ 2 := by
    unfold D
    rw [he x]
    ring
  have cf : Continuous (fun x => 3 * (f x) ^ 2) := continuous_const.mul (hf.pow 2)
  have ch : Continuous (fun x => 2 * (h x) ^ 2) := continuous_const.mul (hh.pow 2)
  have cg : Continuous (fun x => 6 * (g x) ^ 2) := continuous_const.mul (hg.pow 2)
  have cs : Continuous (fun x => 3 * (f x) ^ 2 - 2 * (h x) ^ 2) := cf.sub ch
  have cd : Continuous D := cs.add cg
  have hi {u : ℝ → ℝ} (hu : Continuous u) : IntegrableOn u I volume :=
    hu.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hsub {u : ℝ → ℝ} (hu : Continuous u) : IntegrableOn u Γ volume :=
    (hi hu).mono_set hΓ
  have hcD : Continuous (fun x => c * D x) := continuous_const.mul cd
  have hL : Continuous (fun x => 9 * c * (f x) ^ 2) := continuous_const.mul (hf.pow 2)
  have hR : Continuous (fun x => (1 + 2 * c) * (2 * (h x) ^ 2 + c * D x)) :=
    continuous_const.mul (ch.add hcD)
  have htrace : 9 * c * (∫ x in Γ, (f x) ^ 2) ≤
      (1 + 2 * c) * (2 * (∫ x in Γ, (h x) ^ 2) + c * (∫ x in Γ, D x)) := by
    calc
      _ = ∫ x in Γ, 9 * c * (f x) ^ 2 := by rw [integral_const_mul]
      _ ≤ ∫ x in Γ, (1 + 2 * c) * (2 * (h x) ^ 2 + c * D x) := by
        refine integral_mono (hsub hL) (hsub hR) ?_
        intro x
        change 9 * c * (f x) ^ 2 ≤ (1 + 2 * c) * (2 * (h x) ^ 2 + c * D x)
        rw [he x, hd x]
        linarith only [sq_nonneg (h x - c * (h x + 3 * g x))]
      _ = _ := by
        rw [integral_const_mul, integral_add (hsub ch) (hsub hcD),
          integral_const_mul, integral_const_mul]
  have hn (x : ℝ) : 0 ≤ D x := by
    rw [hd x]
    exact sq_nonneg _
  have hm : (∫ x in Γ, D x) ≤ ∫ x in I, D x :=
    setIntegral_mono_set (hi cd) (Filter.Eventually.of_forall hn)
      (Filter.Eventually.of_forall fun _ hx => hΓ hx)
  have hw (u : ℝ → ℝ) : (∫ x in I, (u x) ^ 2) = ∫ x in (0 : ℝ)..2 * Real.pi, (u x) ^ 2 := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_Ico_eq_integral_Ioc]
  have hfull : (∫ x in I, D x) =
      3 * (∫ x in (0 : ℝ)..2 * Real.pi, (f x) ^ 2) -
      2 * (∫ x in (0 : ℝ)..2 * Real.pi, (h x) ^ 2) +
      6 * (∫ x in (0 : ℝ)..2 * Real.pi, (g x) ^ 2) := by
    unfold D
    rw [integral_add (hi cs) (hi cg), integral_sub (hi cf) (hi ch), integral_const_mul,
      integral_const_mul, integral_const_mul, hw f, hw h, hw g]
  rw [hfull] at hm
  exact htrace.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm hc.le))
    (add_pos one_pos (mul_pos zero_lt_two hc)).le)

end SteklovOdd
