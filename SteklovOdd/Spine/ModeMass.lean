import Spine.ConstantMode
import Spine.ProfileInf

/-! The symmetric arcs give the same diagonal mass to every real
modulation of a fixed profile, up to the factor one half. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

variable {r i j : ℕ}

theorem mass_baseMode_dilate (α : ℝ) (hr : 0 < r) (a : ℕ →₀ ℝ) :
    bdryL2 (symArcs α (2 * r)) (baseMode r a) = bdryL2 (symArcs α 2) (baseMode 1 a) := by
  let g (x : ℝ) := (trigEval (baseMode 1 a) x) ^ 2
  have hc : Continuous g := (continuous_pow 2).comp (analyticOnNhd_trigEval _).continuous
  have hp : Function.Periodic g (2 * Real.pi) := by
    intro x
    simp only [g, trigEval_periodic (baseMode 1 a) x]
  unfold bdryL2
  simp only [eval_baseMode_dilate r]
  exact symArcs_integral_dilate α hr hc hp

private theorem weighted_mode_pair {Γ : Set ℝ}
    (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    {p u v : TrigPoly} {f g : ℝ → ℝ}
    (hf : ∀ x, trigEval u x = trigEval p x * f x)
    (hg : ∀ x, trigEval v x = trigEval p x * g x) :
    massPair Γ u v = ∫ x in (0 : ℝ)..2 * Real.pi,
      (diskDensity Γ x * (trigEval p x) ^ 2) * (f x * g x) := by
  unfold massPair
  rw [← diskDensity_mul_integral hΓ hm (fun x => trigEval u x * trigEval v x)]
  apply congrArg (fun h : ℝ → ℝ => ∫ x in (0 : ℝ)..2 * Real.pi, h x)
  funext x
  rw [hf, hg]
  ring

/-- The diagonal case uses the zero difference frequency. For i < j the
two frequencies are strictly between 0 and 2r, so all four entries vanish. -/
theorem mode_mass_block (α : ℝ) (hij : i ≤ j) (hj : 0 < j) (hjr : j < r)
    (a : ℕ →₀ ℝ) :
    let Γ := symArcs α (2 * r)
    let D := if i = j then bdryL2 Γ (baseMode r a) else 0
    massPair Γ (cosMode r a i) (cosMode r a j) = D / 2 ∧
    massPair Γ (sinMode r a i) (sinMode r a j) = D / 2 ∧
    massPair Γ (cosMode r a i) (sinMode r a j) = 0 ∧
    massPair Γ (sinMode r a i) (cosMode r a j) = 0 := by
  intro Γ D
  let p := baseMode r a
  let w (x : ℝ) := diskDensity Γ x * (trigEval p x) ^ 2
  have hr := hj.trans hjr
  have hm : 0 < 2 * r := by omega
  have hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1
  have hg : MeasurableSet Γ := measurableSet_symArcs _ _
  have hw : ∀ a b, IntervalIntegrable w volume a b :=
    diskDensity_mul_integrable hg
      (show Continuous (fun x => (trigEval p x) ^ 2) from
        (continuous_pow 2).comp (analyticOnNhd_trigEval p).continuous)
  have hp : Function.Periodic w (2 * Real.pi / ((2 * r : ℕ) : ℝ)) := by
    intro x
    unfold w p Γ
    rw [diskDensity_symArcs_periodic α hm x, eval_baseMode_anti hr, neg_sq]
  have hplus := weighted_trig_zero hm hw hp (n := i + j) (by omega) (by omega)
  have hminus :
      (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.cos (((j - i : ℕ) : ℝ) * x)) = D ∧
      (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.sin (((j - i : ℕ) : ℝ) * x)) = 0 := by
    by_cases h : i = j
    · simp only [D, h, ↓reduceIte, Nat.sub_self, Nat.cast_zero, zero_mul,
        Real.cos_zero, Real.sin_zero, mul_one, mul_zero, intervalIntegral.integral_zero,
        and_true]
      exact diskDensity_bdryL2 hΓ hg p
    · unfold D
      rw [if_neg h]
      exact weighted_trig_zero hm hw hp (by omega) (by omega)
  have hir := hij.trans_lt hjr
  rw [weighted_mode_pair hΓ hg (eval_cosMode hir a) (eval_cosMode hjr a),
    weighted_mode_pair hΓ hg (eval_sinMode hir a) (eval_sinMode hjr a),
    weighted_mode_pair hΓ hg (eval_cosMode hir a) (eval_sinMode hjr a),
    weighted_mode_pair hΓ hg (eval_sinMode hir a) (eval_cosMode hjr a)]
  exact weighted_trig_block hij hw hplus hminus

end SteklovOdd
