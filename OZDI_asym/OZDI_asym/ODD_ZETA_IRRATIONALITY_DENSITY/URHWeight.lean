import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHInterpolation
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A real power weight for absolute Newton convergence

At a real point x the ratio of successive basis norms is
1 + (x−1)/(k+1). A positive exponent t above x−1 bounds each
partial product by exp(t H_k).
-/

noncomputable section

namespace Secondgen.Admission.OddURH

private theorem basis_harmonic_bound {x t : ℝ} (hx : 0 < x)
    (hxt : x - 1 ≤ t) (k : ℕ) :
    ‖basis (x : ℂ) k‖ ≤ Real.exp (t * (harmonic k : ℝ)) := by
  induction k with
  | zero => simp [basis_zero, harmonic_zero]
  | succ k ih =>
    have hk : 0 < (k : ℝ) + 1 := by positivity
    have hnum : ‖(x : ℂ) + (k : ℂ)‖ = x + (k : ℝ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add,
        Complex.norm_of_nonneg (by positivity)]
    have hden : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one,
        ← Complex.ofReal_add, Complex.norm_of_nonneg hk.le]
    have hstep : (x + (k : ℝ)) / ((k : ℝ) + 1) ≤
        Real.exp (t * ((k : ℝ) + 1)⁻¹) := by
      calc
        _ = (x - 1) * ((k : ℝ) + 1)⁻¹ + 1 := by field_simp <;> ring
        _ ≤ t * ((k : ℝ) + 1)⁻¹ + 1 :=
          add_le_add_left (mul_le_mul_of_nonneg_right hxt (inv_nonneg.mpr hk.le)) 1
        _ ≤ _ := Real.add_one_le_exp _
    rw [basis_succ, norm_div, norm_mul, hnum, hden, mul_div_assoc, harmonic_succ]
    simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
    rw [mul_add, Real.exp_add]
    exact mul_le_mul ih hstep (by positivity) (Real.exp_pos _).le

/-- This majorant works also at 0 < x ≤ 1, so a single argument covers
the whole interval needed for the continuation. -/
theorem basis_power_bound {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
    (hxt : x - 1 ≤ t) (k : ℕ) :
    ‖basis (x : ℂ) k‖ ≤ Real.exp t * ((k : ℝ) + 1) ^ t := by
  have hh : (harmonic k : ℝ) ≤ 1 + Real.log ((k : ℝ) + 1) := by
    by_cases hk : k = 0
    · simp [hk, harmonic_zero]
    · have hp : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      exact (harmonic_le_one_add_log k).trans
        (add_le_add_right (Real.log_le_log hp (le_add_of_nonneg_right zero_le_one)) 1)
  calc
    _ ≤ Real.exp (t * (harmonic k : ℝ)) := basis_harmonic_bound hx hxt k
    _ ≤ Real.exp (t * (1 + Real.log ((k : ℝ) + 1))) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh ht)
    _ = _ := by
      rw [mul_add, mul_one, Real.exp_add, mul_comm t (Real.log _),
        Real.rpow_def_of_pos (by positivity : 0 < (k : ℝ) + 1)]

theorem control_of_weighted {f : ℕ → ℂ}
    (h : ∀ t : ℝ, 0 < t → t < 1 / 4 →
      Summable (fun k : ℕ => ((k : ℝ) + 1) ^ t * ‖delta f k‖)) :
    Control f (5 / 4) := by
  intro x hx hcut
  have hgap : max 0 (x - 1) < (1 / 4 : ℝ) :=
    max_lt (by norm_num) (by linarith only [hcut])
  obtain ⟨t, hlow, hhigh⟩ := exists_between hgap
  obtain ⟨ht, hxt⟩ := max_lt_iff.mp hlow
  refine ((h t ht hhigh).mul_left (Real.exp t)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun k => ?_)
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (basis_power_bound hx ht.le hxt.le k) (norm_nonneg _)

#print axioms basis_power_bound
#print axioms control_of_weighted

end Secondgen.Admission.OddURH

end
