import PreLean.Spine.Admission.PAHVRBRShift
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Bounds on the surviving terms after finite shifts

The difference between a surviving base and each removed base is at
most the corresponding GP point. Their product gives the reciprocal
square of a factorial.
-/

namespace Secondgen.Admission

private theorem brFactor_step_bound {d m : ℕ} (hm : d + 1 < m) :
    ‖brFactor (d + 1) m‖ ≤ ‖brFactor d m‖ * point (d + 1) := by
  rw [brFactor_succ, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_sub_rev]
  unfold brBase
  rw [← Complex.ofReal_sub, add_sub_add_left_eq_sub,
    Complex.norm_of_nonneg (sub_nonneg.mpr (point_strictAnti hm).le)]
  exact sub_le_self _ (point_mem m).1

theorem brFactor_bound {d m : ℕ} (hm : d < m) :
    ‖brFactor d m‖ ≤ 1 / ((Nat.factorial (d + 1) : ℝ) ^ 2) := by
  induction d with
  | zero => simp [brFactor]
  | succ d ih =>
    refine (brFactor_step_bound hm).trans ?_
    refine (mul_le_mul_of_nonneg_right (ih ((Nat.lt_succ_self d).trans hm))
      (point_mem (d + 1)).1).trans_eq ?_
    have hcast : ((d + 1 + 1 : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) + 1 := Nat.cast_succ (d + 1)
    rw [point, Nat.factorial_succ (d + 1), Nat.cast_mul, hcast, mul_pow,
      div_mul_div_comm, one_mul, mul_comm]

theorem brFactor_four_bound {d m : ℕ} (hm : d < m) :
    ‖brFactor d m‖ ≤ (1 / 4 : ℝ) ^ d := by
  induction d with
  | zero => simp [brFactor]
  | succ d ih =>
    have hq : point (d + 1) ≤ 1 / 4 :=
      (point_strictAnti.antitone (Nat.succ_le_succ (Nat.zero_le d))).trans_eq (by norm_num [point])
    rw [pow_succ]
    exact (brFactor_step_bound hm).trans
      (mul_le_mul (ih ((Nat.lt_succ_self d).trans hm)) hq (point_mem _).1 (by positivity))

theorem brBase_exp_bound {d m : ℕ} (hm : d < m) (N : ℕ) :
    ‖brBase m ^ N‖ ≤ Real.exp ((N : ℝ) * point (d + 1)) := by
  rw [norm_pow, brBase, Complex.norm_of_nonneg (add_nonneg zero_le_one (point_mem m).1),
    Real.exp_nat_mul]
  apply pow_le_pow_left₀ (add_nonneg zero_le_one (point_mem m).1)
  calc
    _ ≤ 1 + point (d + 1) := add_le_add le_rfl (point_strictAnti.antitone (Nat.succ_le_of_lt hm))
    _ ≤ _ := by rw [add_comm]; exact Real.add_one_le_exp _

end Secondgen.Admission
