import AHVRReverse

namespace AHVR

open Set MeasureTheory

/-- The integrating factor for a continuous coefficient on the positive half-line.
The cutoff below the two endpoints gives a globally continuous integrand for FTC. -/
theorem scalarODE_integrating_factor {A c : ℝ → ℝ}
    (hc : ContinuousOn c (Ioi 0))
    (hA : ∀ x, 0 < x → HasDerivAt A (c x * A x) x)
    {a : ℝ} (ha : 0 < a) :
    ∃ e : ℝ, 0 < e ∧ A a * e = A 1 := by
  let d := min a 1 / 2
  have hd : 0 < d := half_pos (lt_min ha zero_lt_one)
  have hda : d < a :=
    lt_of_lt_of_le (half_lt_self (lt_min ha zero_lt_one)) (min_le_left a 1)
  have hd1 : d < 1 :=
    lt_of_lt_of_le (half_lt_self (lt_min ha zero_lt_one)) (min_le_right a 1)
  let c' := fun x : ℝ => c (max d x)
  have hc' : Continuous c' := by
    apply continuous_iff_continuousAt.2
    intro x
    have hm : 0 < max d x := hd.trans_le (le_max_left _ _)
    have hcx : ContinuousAt c (max d x) :=
      hc.continuousAt (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hm))
    have hmax : Continuous (fun t : ℝ => max d t) := continuous_const.max continuous_id
    exact hcx.comp hmax.continuousAt
  let F := fun x : ℝ => ∫ t in (1 : ℝ)..x, c' t
  let P := fun x : ℝ => A x * Real.exp (-F x)
  have hP : ∀ x ∈ Ioi d, HasDerivAt P 0 x := by
    intro x hx
    have hx' : d < x := hx
    have hF : HasDerivAt F (c x) x := by
      simpa only [F, c', max_eq_right hx'.le] using
        (hc'.integral_hasStrictDerivAt 1 x).hasDerivAt
    have hE : HasDerivAt (fun t : ℝ => Real.exp (-F t))
        (Real.exp (-F x) * (-c x)) x := hF.fun_neg.exp
    change HasDerivAt (fun t : ℝ => A t * Real.exp (-F t)) 0 x
    apply ((hA x (hd.trans hx')).fun_mul hE).congr_deriv
    change (c x * A x) * Real.exp (-F x) + A x * (Real.exp (-F x) * (-c x)) = 0
    ring
  have hconstant : P a = P 1 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (hP x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hP x hx).deriv) hda hd1
  refine ⟨Real.exp (-F a), Real.exp_pos _, ?_⟩
  simpa [P, F] using hconstant

theorem positive_of_scalarODE {A c : ℝ → ℝ}
    (hc : ContinuousOn c (Ioi 0))
    (hA : ∀ x, 0 < x → HasDerivAt A (c x * A x) x)
    (h₁ : 0 < A 1) {a : ℝ} (ha : 0 < a) : 0 < A a := by
  obtain ⟨e, he, h⟩ := scalarODE_integrating_factor hc hA ha
  exact pos_of_mul_pos_left (h.symm ▸ h₁) he.le

/-- A normalized ODE for the actual primitive-character completion implies the
all-character textbook statement. -/
theorem textbookGRH_of_scalarODE
    (h : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ∀ τ : ℝ, ∃ c : ℝ → ℝ, ContinuousOn c (Ioi 0) ∧
        (∀ a, 0 < a → HasDerivAt (Character.amplitude χ τ)
          (c a * Character.amplitude χ τ a) a) ∧ Character.amplitude χ τ 1 = 1) :
    CayleyGRHStrong.TextbookGeneralizedRiemannHypothesis := by
  apply textbookGRH_of_positiveAmplitude
  intro N _ χ hχ τ a ha
  obtain ⟨c, hc, hdiff, h1⟩ := h N χ hχ τ
  exact positive_of_scalarODE hc hdiff (by simpa only [h1] using (zero_lt_one : (0 : ℝ) < 1)) ha

end AHVR
