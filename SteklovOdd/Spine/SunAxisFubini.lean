import Spine.SunKrad
import Mathlib.MeasureTheory.Integral.Prod

/-! Translating a column preserves the integral of its absolute value on
a full period. Thus the reflected difference is integrable against every
finite measure in the second coordinate, including endpoint masses. -/

namespace SteklovOdd

open Set Filter MeasureTheory

noncomputable def sunDX (x y : ℝ) : ℝ := sunK (x-y) - sunK (x+y)

theorem sunK_intervalIntegrable (a b : ℝ) : IntervalIntegrable sunK volume a b := by
  refine sunK_periodic.intervalIntegrable₀ Real.two_pi_pos.ne' ?_ a b
  rw [intervalIntegrable_iff_integrableOn_Ico_of_le Real.two_pi_pos.le]
  have hi : IntegrableOn (fun x => sunK (0-x)) (Ico (0:ℝ) (2*Real.pi)) :=
    (sunK_row_memLp 0).integrable one_le_two
  simpa only [zero_sub, sunK_neg] using hi

private theorem sunDX_as_rows (x y : ℝ) :
    sunDX x y = sunK (y-x) - sunK (-y-x) := by
  rw [sunDX, show y-x = -(x-y) by ring, show -y-x = -(x+y) by ring,
    sunK_neg, sunK_neg]

private theorem sunDX_subset : Ioc (0:ℝ) Real.pi ⊆ Ico (0:ℝ) (2*Real.pi) :=
  fun _ hx => ⟨hx.1.le, by linarith only [hx.2, Real.pi_pos]⟩

theorem sunDX_column (y : ℝ) :
    IntegrableOn (fun x => sunDX x y) (Ioc (0:ℝ) Real.pi) := by
  have hi (t : ℝ) : IntegrableOn (fun x => sunK (t-x)) (Ico (0:ℝ) (2*Real.pi)) :=
    (sunK_row_memLp t).integrable one_le_two
  simp only [sunDX_as_rows]
  exact ((hi y).mono_set sunDX_subset).sub ((hi (-y)).mono_set sunDX_subset)

private theorem sunDX_column_norm (y : ℝ) :
    (∫ x in Ico (0:ℝ) (2*Real.pi), ‖sunK (y-x)‖) =
      ∫ x in Ico (0:ℝ) (2*Real.pi), ‖sunK x‖ := by
  let f (t : ℝ) := ‖sunK t‖
  have hp : Function.Periodic f (2*Real.pi) := by
    intro t
    unfold f
    rw [sunK_periodic t]
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2*Real.pi) f y
  rw [sub_zero, show (∫ x in y-2*Real.pi..y, f x) = ∫ x in (0:ℝ)..2*Real.pi, f x by
    simpa only [sub_add_cancel, zero_add] using hp.intervalIntegral_add_eq (y-2*Real.pi) 0,
    intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, ← restrict_Ico_eq_restrict_Ioc] at h
  exact h

private theorem sunDX_kernel (μ : Measure ℝ) [IsFiniteMeasure μ]
    {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable (fun p : ℝ × ℝ => sunK (g p.2-p.1))
      ((volume.restrict (Ico (0:ℝ) (2*Real.pi))).prod μ) := by
  have hm : Measurable (fun p : ℝ × ℝ => sunK (g p.2-p.1)) :=
    sunK_measurable.comp ((hg.comp measurable_snd).sub measurable_fst)
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact Eventually.of_forall fun y => (sunK_row_memLp (g y)).integrable one_le_two
  · simp only [sunDX_column_norm]
    exact integrable_const _

theorem sunDX_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun p : ℝ × ℝ => sunDX p.1 p.2)
      ((volume.restrict (Ioc (0:ℝ) Real.pi)).prod μ) := by
  have h := (sunDX_kernel μ (g := fun y => y) measurable_id).sub
    (sunDX_kernel μ (g := fun y => -y) measurable_id.neg)
  simp only [sunDX_as_rows]
  exact h.mono_measure (Measure.prod_mono (Measure.restrict_mono sunDX_subset le_rfl) le_rfl)

theorem sunDX_fubini (μ : Measure ℝ) [IsFiniteMeasure μ] {l r : ℝ}
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ Real.pi) :
    (∫ x in l..r, (∫ y, sunDX x y ∂μ)) =
      ∫ y, (∫ x in l..r, sunK (x-y) - sunK (x+y)) ∂μ := by
  have hs : Ioc l r ⊆ Ioc (0:ℝ) Real.pi :=
    fun _ hx => ⟨hl.trans_lt hx.1, hx.2.trans hr⟩
  have hi : Integrable (Function.uncurry sunDX) ((volume.restrict (Ioc l r)).prod μ) :=
    (sunDX_integrable μ).mono_measure
      (Measure.prod_mono (Measure.restrict_mono hs le_rfl) le_rfl)
  simp only [intervalIntegral.integral_of_le hlr]
  exact integral_integral_swap hi

#print axioms sunK_intervalIntegrable
#print axioms sunDX_column
#print axioms sunDX_integrable
#print axioms sunDX_fubini

end SteklovOdd
