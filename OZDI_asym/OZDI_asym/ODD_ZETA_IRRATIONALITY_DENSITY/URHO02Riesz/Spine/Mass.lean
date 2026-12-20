import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandOrder
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHInfrastructure.Spine.Fields

/-!
The first positive sample controls the reciprocal-square sum over all
completed zeros, including multiplicities. Only the closed strip is used.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02Riesz

open GrandReadout Infrastructure

theorem reciprocal_kernel_le {u : ℝ} (hu : 2 ≤ u) (hu' : u ≤ 3) (t : ℝ) :
    1 / (1 + t^2) ≤ 3 * (u / (u^2 + t^2)) := by
  have hp : 0 < u := by linarith
  rw [← mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu' hp.le,
    mul_le_mul_of_nonneg_right (show 1 ≤ 3 * u by linarith) (sq_nonneg t)]

variable {Z : ℂ → Prop} (D : Completion Z)

/-- A centered zero is between −1/2 and 1/2 by reflection, so the
horizontal distance to the first anchor lies in [2,3]. -/
theorem mass_le_first_pole (i : D.Root) :
    (D.mass i : ℝ) / (1 + i.val.im^2) ≤ 3 * D.pole 0 i := by
  have hr := D.strip i.val i.property
  have hl : -i.val.re ≤ 1/2 := D.strip (mirror i.val) (D.fe.reflect i.property)
  have ha : oddAnchor 0 = 5/2 := by norm_num [oddAnchor]
  have h := reciprocal_kernel_le (u := oddAnchor 0 - i.val.re)
    (by linarith) (by linarith) i.val.im
  have he : (D.mass i : ℝ) / (1 + i.val.im^2) =
      (D.mass i : ℝ) * (1 / (1 + i.val.im^2)) := by rw [← mul_div_assoc, mul_one]
  rw [he, Completion.pole, mul_left_comm (3 : ℝ)]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

/-- The single real sample at s = 3 suffices. -/
theorem reciprocal_mass_summable (h : Summable (D.pole 0)) :
    Summable (fun i : D.Root => (D.mass i : ℝ) / (1 + i.val.im^2)) :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (mass_le_first_pole D)
    (h.mul_left (3 : ℝ))

theorem reciprocal_mass_of_expansion (h : D.FullExpansion) :
    Summable (fun i : D.Root => (D.mass i : ℝ) / (1 + i.val.im^2)) :=
  reciprocal_mass_summable D (h 0).summable

theorem field_reciprocal_mass {K : Type} [Field K] [NumberField K]
    (F : FieldCompletion K) (h : F.object.OrderBound) :
    Summable (fun i : F.object.completion.Root =>
      (F.object.completion.mass i : ℝ) / (1 + i.val.im^2)) :=
  reciprocal_mass_of_expansion F.object.completion (F.object.readings h).1

end Secondgen.Admission.OddURH.O02Riesz

end
