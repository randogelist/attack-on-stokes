import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
AX03 and the uniform localization estimate of BX07.
The recurrence for the unnormalized quotient works over ℚ and keeps
the evaluation at 1 independent of division by 1 - x.
-/
noncomputable section

namespace OddZetaTwoThirds.Localization

open Polynomial

/-- The polynomial (1 - Tₘ) / (1 - X), before division by m². -/
def raw : ℕ → ℚ[X]
  | 0 => 0
  | 1 => 1
  | n + 2 => C 2 * (X * raw (n + 1)) - raw n + C 2

def Q (m : ℕ) (x : ℝ) : ℝ := (raw m).eval₂ (Rat.castHom ℝ) x

@[simp] theorem Q_zero (x : ℝ) : Q 0 x = 0 := by
  simp [Q, raw]

@[simp] theorem Q_one (x : ℝ) : Q 1 x = 1 := by
  simp [Q, raw]

theorem Q_step (n : ℕ) (x : ℝ) :
    Q (n + 2) x = 2 * (x * Q (n + 1) x) - Q n x + 2 := by
  unfold Q
  rw [raw, eval₂_add, eval₂_sub, eval₂_mul, eval₂_mul, eval₂_C, eval₂_X] <;> norm_num

theorem Q_at_one (m : ℕ) : Q m 1 = (m : ℝ) ^ 2 := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ h₁ =>
    rw [Q_step, h₁, h₀]
    push_cast
    ring

theorem raw_ne_zero {m : ℕ} (hm : 0 < m) : raw m ≠ 0 := by
  intro h
  have he := Q_at_one m
  rw [Q, h, eval₂_zero] at he
  exact (show 0 < (m : ℝ) ^ 2 by positivity).ne he

theorem raw_natDegree (m : ℕ) : (raw m).natDegree = m - 1 := by
  induction m using Nat.twoStepInduction with
  | zero => simp [raw]
  | one => simp [raw]
  | more n h₀ h₁ =>
    have hd : (C (2 : ℚ) * (X * raw (n + 1))).natDegree = n + 1 := by
      rw [natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)),
        natDegree_X_mul (raw_ne_zero (Nat.succ_pos n)), h₁] <;> simp
    have hlt : (raw n).natDegree < (C (2 : ℚ) * (X * raw (n + 1))).natDegree := by
      rw [h₀, hd]
      exact Nat.lt_succ_of_le (Nat.sub_le n 1)
    rw [raw, natDegree_add_C, natDegree_sub_eq_left_of_natDegree_lt hlt, hd] <;> simp

/-- Chebyshev polynomial of the first kind, evaluated at a real argument. -/
def T (m : ℕ) (x : ℝ) : ℝ := 1 - (1 - x) * Q m x

@[simp] theorem T_zero (x : ℝ) : T 0 x = 1 := by simp [T]
@[simp] theorem T_one (x : ℝ) : T 1 x = x := by simp [T]
@[simp] theorem T_at_one (m : ℕ) : T m 1 = 1 := by simp [T]

theorem T_step (n : ℕ) (x : ℝ) :
    T (n + 2) x = 2 * x * T (n + 1) x - T n x := by
  unfold T
  rw [Q_step]
  ring

private def S (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => T n x + x * S x n

private theorem T_succ (x : ℝ) (m : ℕ) :
    T (m + 1) x = x * T m x - (1 - x ^ 2) * S x m := by
  induction m with
  | zero => simp [S]
  | succ n ih =>
    rw [T_step, S, ih]
    ring

private theorem energy (x : ℝ) (m : ℕ) :
    T m x ^ 2 + (1 - x ^ 2) * S x m ^ 2 = 1 := by
  induction m with
  | zero => simp [S]
  | succ n ih =>
    rw [T_succ, S]
    calc
      _ = T n x ^ 2 + (1 - x ^ 2) * S x n ^ 2 := by ring
      _ = 1 := ih

theorem abs_T_unit (m : ℕ) {x : ℝ} (hx : |x| ≤ 1) : |T m x| ≤ 1 := by
  have hsq : x ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hbound : T m x ^ 2 ≤ 1 := by
    exact (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg (S x m)))).trans_eq (energy x m)
  apply abs_le.mpr
  constructor
  · nlinarith only [hbound, sq_nonneg (T m x + 1)]
  · nlinarith only [hbound, sq_nonneg (T m x - 1)]

theorem abs_T_outer {x : ℝ} (hx : 1 ≤ |x|) (m : ℕ) :
    |T m x| ≤ (3 * |x|) ^ m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [T_one, pow_one]
    linarith
  | more n h₀ h₁ =>
    rw [T_step]
    calc
      _ ≤ |2 * x * T (n + 1) x| + |T n x| := abs_sub _ _
      _ ≤ 2 * |x| * (3 * |x|) ^ (n + 1) + (3 * |x|) ^ n := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₀
      _ ≤ (3 * |x|) ^ (n + 2) := by
        have h : 0 ≤ 3 * |x| ^ 2 - 1 := by nlinarith
        have hp : 0 ≤ (3 * |x|) ^ n := by positivity
        rw [pow_succ _ (n + 1), pow_succ _ n]
        nlinarith only [mul_nonneg h hp]

/-- The removable value at the right endpoint is specified explicitly. -/
def B (m : ℕ) (x : ℝ) : ℝ :=
  if x = 1 then 1 else (1 - T m x) / ((m : ℝ) ^ 2 * (1 - x))

@[simp] theorem B_at_one (m : ℕ) : B m 1 = 1 := by simp [B]

def BPoly (m : ℕ) : ℚ[X] := C (((m : ℚ) ^ 2)⁻¹) * raw m

theorem BPoly_natDegree {m : ℕ} (hm : 0 < m) :
    (BPoly m).natDegree = m - 1 := by
  have hu : IsUnit (((m : ℚ) ^ 2)⁻¹) := isUnit_iff_ne_zero.mpr (by positivity)
  rw [BPoly, natDegree_C_mul_of_isUnit hu, raw_natDegree]

theorem eval₂_BPoly {m : ℕ} (hm : 0 < m) (x : ℝ) :
    (BPoly m).eval₂ (Rat.castHom ℝ) x = B m x := by
  rw [BPoly, eval₂_mul, eval₂_C, map_inv₀, map_pow, map_natCast]
  change ((m : ℝ) ^ 2)⁻¹ * Q m x = B m x
  have hm' : 0 < (m : ℝ) ^ 2 := by positivity
  by_cases hx : x = 1
  · subst x
    rw [B_at_one, Q_at_one, inv_mul_cancel₀ hm'.ne']
  · rw [B, if_neg hx, T, sub_sub_cancel]
    have hne : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    apply (eq_div_iff (mul_ne_zero hm'.ne' hne)).mpr
    calc
      _ = ((m : ℝ) ^ 2)⁻¹ * (m : ℝ) ^ 2 * ((1 - x) * Q m x) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hm'.ne', one_mul]

private theorem abs_B_majorant {m : ℕ} {x Y : ℝ} (hx : x < 1)
    (hY : 1 ≤ Y) (hT : |T m x| ≤ Y) :
    |B m x| ≤ 2 / ((m : ℝ) ^ 2 * (1 - x)) * Y := by
  have hd := mul_nonneg (sq_nonneg (m : ℝ)) (sub_nonneg.mpr hx.le)
  rw [B, if_neg hx.ne, abs_div, abs_of_nonneg hd, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hd
  refine (abs_sub _ _).trans ?_
  rw [abs_one]
  linarith

theorem abs_B_unit (m : ℕ) {x : ℝ} (hl : -1 ≤ x) (hu : x < 1) :
    |B m x| ≤ 2 / ((m : ℝ) ^ 2 * (1 - x)) := by
  simpa only [mul_one] using
    abs_B_majorant hu le_rfl (abs_T_unit m (abs_le.mpr ⟨hl, hu.le⟩))

theorem abs_B_outer (m : ℕ) {x : ℝ} (hx : x ≤ -1) :
    |B m x| ≤ 2 * (3 * |x|) ^ m / ((m : ℝ) ^ 2 * (1 - x)) := by
  have h : 1 ≤ |x| := by linarith [neg_le_abs x]
  have hp : 1 ≤ 3 * |x| := by linarith
  rw [← div_mul_eq_mul_div]
  exact abs_B_majorant (by linarith) (one_le_pow₀ hp) (abs_T_outer h m)

/-- BX07 with W = 100. -/
def argument (a z : ℝ) : ℝ := 1 - 2 * (z ^ 2 - a ^ 2) / (100 ^ 2 - a ^ 2)

@[simp] theorem argument_self (a : ℝ) : argument a a = 1 := by simp [argument]

private theorem outer_scale {a z : ℝ} (ha : 0 < a) (ha' : a ≤ 11)
    (hx : argument a z ≤ -1) : 3 * |argument a z| ≤ (z / a) ^ 2 := by
  have hd : 0 < (100 : ℝ) ^ 2 - a ^ 2 := by nlinarith
  have h : 6 * a ^ 2 ≤ (100 : ℝ) ^ 2 - a ^ 2 := by nlinarith
  rw [abs_of_nonpos (show argument a z ≤ 0 by linarith), argument, div_pow]
  calc
    _ ≤ 6 * z ^ 2 / (100 ^ 2 - a ^ 2) := by
      have hv := div_le_div_of_nonneg_right
        (show 2 * (z ^ 2 - a ^ 2) ≤ 2 * z ^ 2 by nlinarith) hd.le
      rw [show (6 : ℝ) * z ^ 2 / (100 ^ 2 - a ^ 2) =
        3 * (2 * z ^ 2 / (100 ^ 2 - a ^ 2)) by ring]
      linarith
    _ ≤ z ^ 2 / a ^ 2 := by
      apply (div_le_div_iff₀ hd (show 0 < a ^ 2 by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg z)]

/-- Uniform bound [K]. Only the rational inequality defining m is needed. -/
theorem kernel_bound {a z δ : ℝ} {m : ℕ}
    (ha : 0 < a) (ha' : a ≤ 11) (hz : a < z)
    (hm : 40000 ≤ (m : ℝ) ^ 2 * δ) :
    |B m (argument a z)| ≤ δ / (4 * (z ^ 2 - a ^ 2)) * (z / a) ^ (2 * m) := by
  have hv : 0 < z ^ 2 - a ^ 2 := by nlinarith
  have hd : 0 < (100 : ℝ) ^ 2 - a ^ 2 := by nlinarith
  have hm' : 0 < (m : ℝ) ^ 2 := by
    refine lt_of_le_of_ne (sq_nonneg _) ?_
    intro he
    rw [← he] at hm
    linarith
  have hx : argument a z < 1 := by
    unfold argument
    exact sub_lt_self _ (div_pos (by positivity) hd)
  have hratio : 1 ≤ (z / a) ^ (2 * m) := one_le_pow₀ ((one_le_div₀ ha).mpr hz.le)
  have hT : |T m (argument a z)| ≤ (z / a) ^ (2 * m) := by
    rcases le_total (-1) (argument a z) with h | h
    · exact (abs_T_unit m (abs_le.mpr ⟨h, hx.le⟩)).trans hratio
    · have h' : 1 ≤ |argument a z| := by linarith [neg_le_abs (argument a z)]
      rw [pow_mul]
      exact (abs_T_outer h' m).trans
        (pow_le_pow_left₀ (by positivity) (outer_scale ha ha' h) m)
  refine (abs_B_majorant hx hratio hT).trans
    (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hratio))
  calc
    _ = (100 ^ 2 - a ^ 2) / ((m : ℝ) ^ 2 * (z ^ 2 - a ^ 2)) := by
      rw [argument, sub_sub_cancel]
      rw [← mul_div_assoc, div_div_eq_mul_div]
      rw [mul_left_comm ((m : ℝ) ^ 2) 2, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    _ ≤ δ / (4 * (z ^ 2 - a ^ 2)) := by
      have h : 4 * (100 ^ 2 - a ^ 2) ≤ (m : ℝ) ^ 2 * δ := by nlinarith
      apply (div_le_div_iff₀ (mul_pos hm' hv) (mul_pos (by norm_num : (0 : ℝ) < 4) hv)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right h hv.le]

/-- BX07 [A] with an arbitrary nonnegative prefactor H in [D].
For the interpolation polynomial one takes H = exp (13 E). -/
theorem test_bound {a z δ H P : ℝ} {m J M : ℕ}
    (ha : 0 < a) (ha' : a ≤ 11) (hz : a < z)
    (hm : 40000 ≤ (m : ℝ) ^ 2 * δ)
    (hδ : 0 < δ) (hv : δ ≤ z ^ 2 - a ^ 2) (hJM : J ≤ M)
    (hH : 0 ≤ H) (hP : |P| ≤ H * ((z ^ 2 - a ^ 2) / δ) ^ J) :
    |P * B m (argument a z) ^ M| ≤ H * (1 / 4) ^ M * (z / a) ^ (2 * m * M) := by
  have hv' : 0 < z ^ 2 - a ^ 2 := hδ.trans_le hv
  have hr : 1 ≤ (z ^ 2 - a ^ 2) / δ := (one_le_div₀ hδ).mpr hv
  have hp := hP.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hJM) hH)
  have hk := pow_le_pow_left₀ (abs_nonneg _) (kernel_bound ha ha' hz hm) M
  have hc : (z ^ 2 - a ^ 2) / δ * (δ / (4 * (z ^ 2 - a ^ 2))) = 1 / 4 := by
    field_simp [hv'.ne', hδ.ne'] <;> ring
  rw [abs_mul, abs_pow]
  refine (mul_le_mul hp hk (pow_nonneg (abs_nonneg _) _) ((abs_nonneg P).trans hp)).trans ?_
  rw [mul_pow, ← mul_assoc, mul_assoc H, ← mul_pow, hc, ← pow_mul]

end OddZetaTwoThirds.Localization
