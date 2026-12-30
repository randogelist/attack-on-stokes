import CollatzDeltaOne.Spine.Ordinary
import CollatzDeltaOne.Spine.Increments
import CollatzDeltaOne.Spine.Uniform

namespace CollatzDeltaOne
open Filter Topology
set_option autoImplicit false

theorem small_steps {A : ℝ} (ha : Tendsto Inverse.signed atTop (𝓝 A)) :
    Squeeze.SmallIncrements Hlog (A / drift) := by
  intro ε he
  obtain ⟨h,hh,ht,hs⟩ :=
    Limit.local_small_shift_limit (centered_bound (A / drift)) (approximate ha) ε he
  refine ⟨h,hh,ht,?_⟩
  apply (hs.comp (Squeeze.shift h)).congr'
  filter_upwards [eventually_ge_atTop h] with x hx
  simp only [Function.comp_apply, sub_add_cancel, centered, max_eq_left (hh.le.trans hx),
    max_eq_left (sub_nonneg.mpr hx)]
  ring

theorem basin {A : ℝ} (ha : Tendsto Inverse.signed atTop (𝓝 A)) (hA : 0 ≤ A) :
    Tendsto share atTop (𝓝 (A / drift)) ∧ A / drift ≤ 1 := by
  have hp := Squeeze.density (div_nonneg hA drift_pos.le)
    profile_bounds window (small_steps ha)
  exact ⟨share_limit hp, le_of_tendsto hp (Eventually.of_forall fun x => (profile_bounds x).2)⟩

/-- This part makes no assertion of strict positivity. -/
theorem density_of_shell (hm : Inverse.ShellMix) :
    ∃ A : ℝ, Tendsto Inverse.mass atTop (𝓝 A) ∧
      0 ≤ A ∧ A / drift ≤ 1 ∧ Tendsto share atTop (𝓝 (A / drift)) := by
  obtain ⟨A,hs,ha⟩ := Inverse.limits_of_shell hm
  have hp : 0 ≤ A := by
    apply ge_of_tendsto ha
    refine Eventually.of_forall ?_
    intro t
    unfold Inverse.mass
    exact Finset.sum_nonneg fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n)
  obtain ⟨ht,hu⟩ := basin hs hp
  exact ⟨A,ha,hp,hu,ht⟩

/-- The arithmetic input only involves a finite inverse layer at a time. -/
def CofinalWeight : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ t in atTop, kappa - ε ≤ Inverse.weight t

theorem of_shell_and_weight (hm : Inverse.ShellMix) (hw : CofinalWeight) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY := by
  obtain ⟨A,ha,_,hu,ht⟩ := density_of_shell hm
  exact ⟨lower_pos,A / drift,lower_of_mass (Inverse.lower_of_frequent ha hw),hu,ht⟩

end CollatzDeltaOne
