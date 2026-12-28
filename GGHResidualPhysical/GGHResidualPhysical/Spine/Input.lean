import GGHResidualCH.main

noncomputable section
namespace GGHResidualPhysical
open GGHResidualCH GGHResidualCH.Window Set MeasureTheory Filter
open scoped Topology
set_option autoImplicit false

variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- BX07. An L² representative on the unit window. -/
def GoodInput (r : ℝ → Z) : Prop :=
  AEStronglyMeasurable r (volume.restrict unitTimes) ∧
  IntervalIntegrable (fun x => ‖r x‖ ^ 2) volume 0 1

theorem good_continuous {r : ℝ → Z} (h : ContinuousOn r unitTimes) : GoodInput r :=
  ⟨h.aestronglyMeasurable_of_subset_isCompact isCompact_Icc measurableSet_Icc (Subset.rfl), (h.norm.pow 2).intervalIntegrable_of_Icc zero_le_one⟩

open Classical in
def clean (i : Option (ℝ → Z)) : Option (ℝ → Z) :=
  match i with
  | none => none
  | some r => if GoodInput r then some r else none

theorem clean_allowed {i : Option (ℝ → Z)} (hi : AllowedInput i) : clean i = i := by
  cases i with
  | none => rfl
  | some r => simp only [clean, if_pos (good_continuous (hi r rfl))]

def windowForce (n : ℕ) (i : Option (ℝ → Z)) := prescribed n (clean i)
def mass (n : ℕ) (r : ℝ → Z) : ℝ := ∫ x in (0:ℝ)..horizon n, ‖windowForce n (some r) x‖ ^ 2

theorem mass_pos (n : ℕ) (r : ℝ → Z) : 0 ≤ mass n r :=
  intervalIntegral.integral_nonneg (horizon_pos n).le (fun _ _ => sq_nonneg _)

theorem mass_good (n : ℕ) {r : ℝ → Z} (hr : GoodInput r) :
    mass n r = dilationMass (horizon n) r := by
  simp only [mass, windowForce, clean, if_pos hr, prescribed, dilationMass]

/-- The nonintegrable branch is used only for the total integral inequality. -/
theorem mix_bound {r : ℝ → Z} (hr : GoodInput r) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    (∫ x in (0:ℝ)..1, ‖evenPart r x + c • oddPart r x‖ ^ 2) ≤ budget r ^ 2 := by
  let F : ℝ → ℝ := fun x => ‖evenPart r x + c • oddPart r x‖ ^ 2
  let G : ℝ → ℝ := fun x => ‖r x‖ ^ 2
  have hi : IntervalIntegrable G volume 0 1 := hr.2
  have hj : IntervalIntegrable (fun x => G (1-x)) volume 0 1 := by
    simpa only [sub_zero, sub_self] using (hi.comp_sub_left 1).symm
  have hB : budget r ^ 2 = ∫ x in (0:ℝ)..1, G x :=
    Real.sq_sqrt (intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _))
  change (∫ x in (0:ℝ)..1, F x) ≤ _
  by_cases hf : IntervalIntegrable F volume 0 1
  · have hf' : IntervalIntegrable (fun x => F (1-x)) volume 0 1 := by
      simpa only [sub_zero, sub_self] using (hf.comp_sub_left 1).symm
    have hpair : (∫ x in (0:ℝ)..1, F x + F (1-x)) ≤
        ∫ x in (0:ℝ)..1, G x + G (1-x) := by
      apply intervalIntegral.integral_mono_on zero_le_one (hf.add hf') (hi.add hj)
      intro x _
      have e : evenPart r (1-x) + c • oddPart r (1-x) =
          evenPart r x - c • oddPart r x := by
        simp only [evenPart, oddPart, sub_sub_cancel]
        module
      have ep : evenPart r x + oddPart r x = r x := by unfold evenPart oddPart; module
      have em : evenPart r x - oddPart r x = r (1-x) := by unfold evenPart oddPart; module
      have hp := parallelogram_law_with_norm ℝ (evenPart r x) (oddPart r x)
      rw [ep, em] at hp
      dsimp only [F, G]
      rw [e, parallelogram_law_with_norm ℝ, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hp]
      have hsq : c ^ 2 ≤ 1 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖oddPart r x‖)]
    rw [intervalIntegral.integral_add hf hf', intervalIntegral.integral_add hi hj,
      intervalIntegral.integral_comp_sub_left F 1, intervalIntegral.integral_comp_sub_left G 1,
      sub_self, sub_zero] at hpair
    rw [hB]
    linarith only [hpair]
  · rw [intervalIntegral.integral_undef hf]
    exact sq_nonneg _

theorem mass_bound (n : ℕ) (r : ℝ → Z) : mass n r ≤ horizon n * budget r ^ 2 := by
  have ht := horizon_pos n
  by_cases h : GoodInput r
  · rw [mass_good n h]
    let T := horizon n
    have hT : 1 ≤ T := by unfold T horizon; simp
    have hi : T⁻¹ ≤ 1 := by rw [← one_div]; exact (div_le_one ht).mpr hT
    have hsub := intervalIntegral.integral_comp_div (a := 0) (b := T)
      (fun x => ‖evenPart r x + T⁻¹ • oddPart r x‖ ^ 2) ht.ne'
    rw [zero_div, div_self ht.ne', smul_eq_mul] at hsub
    exact hsub.le.trans (mul_le_mul_of_nonneg_left (mix_bound h (inv_pos.mpr ht).le hi) ht.le)
  · simp only [mass, windowForce, clean, if_neg h, prescribed, Pi.zero_apply, norm_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0), intervalIntegral.integral_zero]
    exact mul_nonneg ht.le (sq_nonneg _)

end GGHResidualPhysical
end
