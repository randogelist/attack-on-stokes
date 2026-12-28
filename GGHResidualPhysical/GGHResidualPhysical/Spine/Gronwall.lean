import GGHResidualPhysical.Spine.Stop

noncomputable section
namespace GGHResidualPhysical
open GGHResidualCH GGHResidualCH.Window Set MeasureTheory Filter
open scoped Topology
set_option autoImplicit false

/-- BX10. The integral formulation permits merely integrable energy derivatives. -/
theorem integral_gronwall {f y : ℝ → ℝ} {a t : ℝ} (hf : Continuous f) (hy : Continuous y)
    (hn : ∀ x, 0 ≤ f x) (ht : 0 ≤ t)
    (h : ∀ x ∈ Icc 0 t, y x ≤ a + ∫ z in (0:ℝ)..x, f z * y z) :
    y t ≤ a * Real.exp (∫ z in (0:ℝ)..t, f z) := by
  let F (x : ℝ) := ∫ z in (0:ℝ)..x, f z
  let G (x : ℝ) := a + ∫ z in (0:ℝ)..x, f z * y z
  let U (x : ℝ) := G x * Real.exp (-F x)
  have hd (x : ℝ) : HasDerivAt U
      (f x * y x * Real.exp (-F x) + G x * (Real.exp (-F x) * (-f x))) x := by
    have dF : HasDerivAt F (f x) x := (hf.integral_hasStrictDerivAt 0 x).hasDerivAt
    have dG : HasDerivAt G (f x * y x) x :=
      ((hf.mul hy).integral_hasStrictDerivAt 0 x).hasDerivAt.const_add a
    exact dG.mul dF.neg.exp
  have hd' : Differentiable ℝ U := fun x => (hd x).differentiableAt
  have hm : AntitoneOn U (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hd'.continuous.continuousOn
      hd'.differentiableOn
    intro x hx
    rw [(hd x).deriv]
    have hx' : y x ≤ G x := h x (interior_subset hx)
    nlinarith only [mul_le_mul_of_nonneg_right hx'
      (mul_nonneg (hn x) (Real.exp_pos (-F x)).le)]
  have he := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hz : U 0 = a := by simp [U, F, G]
  rw [hz] at he
  change G t * Real.exp (-F t) ≤ a at he
  rw [Real.exp_neg, ← div_eq_mul_inv] at he
  exact (h t (right_mem_Icc.mpr ht)).trans ((div_le_iff₀ (Real.exp_pos _)).mp he)

/-- BX03. A scalar form of the integrated trace identity on each prefix. -/
def Balance (y d : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ x ∈ Icc 0 t, IntervalIntegrable d volume 0 x ∧
    y x = y 0 + ∫ z in (0:ℝ)..x, d z

theorem Balance.le {y d : ℝ → ℝ} {t x : ℝ} (h : Balance y d t) (hx : x ∈ Icc 0 t)
    {g : ℝ → ℝ} (hi : IntervalIntegrable g volume 0 x)
    (he : ∀ᵐ z ∂volume.restrict (Ioc 0 x), d z ≤ g z) :
    y x ≤ y 0 + ∫ z in (0:ℝ)..x, g z := by
  rw [(h x hx).2, intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
  exact add_le_add le_rfl (setIntegral_mono_ae_restrict (h x hx).1.1 hi.1 he)

variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

theorem force_sq_int (n : ℕ) (i : Option (ℝ → Z)) :
    IntervalIntegrable (fun x => ‖windowForce n i x‖ ^ 2) volume 0 (horizon n) := by
  cases i with
  | none =>
    change IntervalIntegrable (fun _ => ‖(0:Z)‖ ^ 2) volume 0 (horizon n)
    exact intervalIntegrable_const
  | some r =>
    by_cases h : GoodInput r
    · have hmeas : AEStronglyMeasurable r (volume.restrict (Ioc 0 1)) :=
        h.1.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      have hr := (memLp_two_iff_integrable_sq_norm hmeas).mpr h.2.1
      have hir := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (hr.integrable (by norm_num))
      have hi' : IntervalIntegrable (fun x => r (1-x)) volume 0 1 := by
        simpa only [sub_self, sub_zero] using (hir.comp_sub_left 1).symm
      have hj' : IntervalIntegrable (fun x => ‖r (1-x)‖ ^ 2) volume 0 1 := by
        simpa only [sub_self, sub_zero] using (h.2.comp_sub_left 1).symm
      have href := (memLp_two_iff_integrable_sq_norm hi'.1.aestronglyMeasurable).mpr hj'.1
      let T := horizon n
      let g := fun x => evenPart r x + T⁻¹ • oddPart r x
      have hg : MemLp g 2 (volume.restrict (Ioc 0 1)) :=
        ((hr.add href).const_smul (1/2:ℝ)).add (((hr.sub href).const_smul (1/2:ℝ)).const_smul T⁻¹)
      have hu : IntervalIntegrable (fun x => ‖g x‖ ^ 2) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
          ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)
      simp only [windowForce, clean, if_pos h, prescribed]
      change IntervalIntegrable (fun x => ‖g (x / T)‖ ^ 2) volume 0 T
      simpa only [zero_div, one_div, inv_inv, div_eq_mul_inv, one_mul] using
        hu.comp_mul_right (c := T⁻¹)
    · simp only [windowForce, clean, if_neg h, prescribed, Pi.zero_apply]
      exact intervalIntegrable_const

end GGHResidualPhysical
end
