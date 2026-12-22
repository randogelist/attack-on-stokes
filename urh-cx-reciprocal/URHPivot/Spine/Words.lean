import URHPivot.Spine.Schur
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

/-!
The verification step on a finite grid uses only integers once the words are supplied.
The factorial is a common denominator. The recurrence tests signs without division.
-/
set_option autoImplicit false

namespace URHConditional.Pivot

abbrev MatZ (n : ℕ) := Fin n → Fin n → ℤ

def stepZ {n : ℕ} (a : MatZ (n+1)) : MatZ n :=
  fun i j => a 0 0 * a i.succ j.succ - a i.succ 0 * a j.succ 0

def check : (n : ℕ) → MatZ n → Bool
  | 0, _ => true
  | n+1, a => decide (0 < a 0 0) && check n (stepZ a)

/-- Recursion squares the common scale. -/
theorem check_iff_pos {n : ℕ} (z : MatZ n) (a : MatQ n) (hs : SymmQ a)
    (w : ℚ) (hw : 0 < w) (hz : ∀ i j, (z i j : ℚ) = w * a i j) :
    check n z = true ↔ Positive a := by
  induction n generalizing w with
  | zero =>
    constructor
    · intro _ v hv
      exact False.elim (hv (funext fun i => Fin.elim0 i))
    · intro _
      rfl
  | succ n ih =>
    have hfirst : 0 < z 0 0 ↔ 0 < a 0 0 := by
      have hh : (0 : ℚ) < (z 0 0 : ℚ) ↔ 0 < a 0 0 := by
        rw [hz 0 0, mul_pos_iff_of_pos_left hw]
      exact_mod_cast hh
    have hstep (i j : Fin n) : (stepZ z i j : ℚ) = w^2 * stepQ a i j := by
      simp only [stepZ, Int.cast_sub, Int.cast_mul, hz, stepQ]
      ring
    rw [positive_iff_step hs]
    simp only [check, Bool.and_eq_true, decide_eq_true_eq]
    exact and_congr hfirst
      (ih (stepZ z) (stepQ a) (step_symm hs) (w^2) (pow_pos hw 2) hstep)

def matrix (c : Code) (m : ℕ) : MatQ m := fun i j => grid c m i.val j.val

theorem matrix_symm (c : Code) (m : ℕ) : SymmQ (matrix c m) := by
  intro i j
  unfold matrix grid
  rw [add_comm (sample c m i.val) (sample c m j.val),
    add_right_comm (11 : ℚ) (i.val : ℚ) (j.val : ℚ)]
  by_cases h : i.val = j.val
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem pass_iff_positive (c : Code) (m : ℕ) :
    Pass c m ↔ 0 < m ∧ Positive (matrix c m) := by
  change (0 < m ∧ LDL (matrix c m)) ↔ _
  exact and_congr Iff.rfl
    ⟨positive_of_ldl, ldl_of_positive _ (matrix_symm c m)⟩

/-- This discharges the rational elimination interface of the earlier drafts. -/
theorem rationalElimination (c : Code) (m : ℕ) (hm : 0 < m)
    (h : ∀ v : Fin m → ℚ, v ≠ 0 →
      0 < ∑ i : Fin m, ∑ j : Fin m, v i * grid c m i.val j.val * v j) :
    Pass c m :=
  (pass_iff_positive c m).mpr ⟨hm, h⟩

def common (m : ℕ) : ℕ := Nat.factorial (2*m + 9)

def wordMatrix (c : Code) (m : ℕ) : MatZ m := fun i j =>
  (word c m i.val + word c m j.val) *
    ((common m / (11 + i.val + j.val) : ℕ) : ℤ) +
    if i.val = j.val then (m : ℤ)^2 * (common m : ℤ) else 0

def test (c : Code) (m : ℕ) : Bool :=
  decide (0 < m) && check m (wordMatrix c m)

private theorem quotient {m : ℕ} (i j : Fin m) :
    ((common m / (11 + i.val + j.val) : ℕ) : ℚ) =
      (common m : ℚ) / (11 + (i.val : ℚ) + (j.val : ℚ)) := by
  have hd : 11 + i.val + j.val ∣ common m := by
    unfold common
    exact Nat.dvd_factorial (by omega) (by omega)
  apply (eq_div_iff (by positivity : (11 : ℚ) + (i.val : ℚ) + (j.val : ℚ) ≠ 0)).mpr
  have h := congrArg (fun x : ℕ => (x : ℚ)) (Nat.div_mul_cancel hd)
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using h

theorem wordMatrix_scale (c : Code) {m : ℕ} (hm : 0 < m) (i j : Fin m) :
    (wordMatrix c m i j : ℚ) =
      ((common m : ℚ) * (m : ℚ)^4) * matrix c m i j := by
  have hm' : 0 < (m : ℚ) := by exact_mod_cast hm
  have hq : (11 : ℚ) + (i.val : ℚ) + (j.val : ℚ) ≠ 0 := by positivity
  unfold wordMatrix matrix grid sample
  by_cases he : i.val = j.val
  · simp only [if_pos he, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, quotient]
    field_simp [hm'.ne', hq] <;> ring
  · simp only [if_neg he, add_zero, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, quotient]
    field_simp [hm'.ne', hq] <;> ring

/-- All sizes, including m = 0 which both sides reject. -/
theorem pass_iff_test (c : Code) (m : ℕ) : Pass c m ↔ test c m = true := by
  rw [pass_iff_positive]
  simp only [test, Bool.and_eq_true, decide_eq_true_eq]
  by_cases hm : 0 < m
  · have hc : 0 < common m := Nat.factorial_pos _
    have hw : 0 < (common m : ℚ) * (m : ℚ)^4 := by positivity
    exact and_congr Iff.rfl
      (check_iff_pos _ _ (matrix_symm c m) _ hw (wordMatrix_scale c hm)).symm
  · simp only [hm, false_and]

end URHConditional.Pivot
