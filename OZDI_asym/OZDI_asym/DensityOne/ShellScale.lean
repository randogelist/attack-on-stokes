import OZDI_asym.DensityOne.Envelope
import OZDI_asym.DensityOne.Gap
import Mathlib.Tactic.FieldSimp

/-! Uniform budgets for the margin, height and coefficient loss on one shell. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

def shellU (R s : ℕ) : ℝ := (R : ℝ) / (s : ℝ)^6

theorem shell_log_lower {i : ℕ} (hs : 8 ≤ shellSize i) :
    4 * (shellSize i : ℝ)^6 ≤ Real.log (((2 : ℕ)^i : ℕ) : ℝ) := by
  let s : ℝ := shellSize i
  have hs' : 8 ≤ s := by unfold s; exact_mod_cast hs
  have h1 : 1 ≤ s := by linarith
  have h16 : s^16 ≤ (i : ℝ) := by unfold s; exact_mod_cast shellSize_pow_le i
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hu := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at hu
    linarith
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  calc
    4 * s^6 ≤ s^7 * (1 / 2) := by
      nlinarith [mul_le_mul_of_nonneg_right hs' (show 0 ≤ s^6 by positivity)]
    _ ≤ (i : ℝ) * Real.log 2 :=
      mul_le_mul ((pow_le_pow_right₀ h1 (by decide : (7 : ℕ) ≤ 16)).trans h16)
        h2 (by norm_num) (Nat.cast_nonneg _)

theorem shellU_one {R s : ℕ} (hs : 8 ≤ s)
    (hlog : 4 * (s : ℝ)^6 ≤ Real.log R) : 1 ≤ shellU R s := by
  have hp : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  apply (one_le_div (pow_pos hp 6)).mpr
  linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) R),
    show 0 ≤ (s : ℝ)^6 by positivity]

theorem shellU_floor {R s : ℕ} (hs : 8 ≤ s) :
    ((R / s^6 : ℕ) : ℝ) ≤ shellU R s := by
  have hp : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  apply (le_div_iff₀ (pow_pos hp 6)).mpr
  exact_mod_cast Nat.div_mul_le_self R (s^6)

/-- The upper estimate is uniform over the shell, including either endpoint. -/
theorem shell_parameters {R s r : ℕ} (hs : 8 ≤ s)
    (hlog : 4 * (s : ℝ)^6 ≤ Real.log R) (hR : 0 < R)
    (hlo : R ≤ r) (hhi : r ≤ 2 * R) :
    movingBox.height r ≤ Real.exp (shellU R s) ∧
    movingBox.base r ∈ Set.Icc (0 : ℝ) (point s) := by
  have hp : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hs' : (8 : ℝ) ≤ s := by exact_mod_cast hs
  have hrl : 4 * (s : ℝ)^6 ≤ Real.log r :=
    hlog.trans (Real.log_le_log (Nat.cast_pos.mpr hR) (Nat.cast_le.mpr hlo))
  have hl : 0 < Real.log r := lt_of_lt_of_le (by positivity) hrl
  constructor
  · apply Real.exp_le_exp.mpr
    apply (div_le_div_iff₀ hl (pow_pos hp 6)).mpr
    have hr : (r : ℝ) ≤ 2 * R := by exact_mod_cast hhi
    calc
      _ ≤ (2 * R : ℝ) * (s : ℝ)^6 :=
        mul_le_mul_of_nonneg_right hr (by positivity)
      _ ≤ (R : ℝ) * Real.log r := by
        have h : 2 * (s : ℝ)^6 ≤ Real.log r := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) R)]
  · refine ⟨div_nonneg zero_le_one hl.le, ?_⟩
    apply one_div_le_one_div_of_le (by positivity : 0 < ((s : ℝ)+1)^2)
    calc
      _ ≤ 4 * (s : ℝ)^2 := by nlinarith
      _ ≤ 4 * (s : ℝ)^6 := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith : 1 ≤ (s : ℝ)) (by decide : (2 : ℕ) ≤ 6))
        (by norm_num)
      _ ≤ _ := hrl

/-- All losses are charged to the same U. The coefficient threshold exp(-U)
is deliberately small enough to avoid sharp determinant constants. -/
theorem shell_gap {R s : ℕ} {M : ℝ} (hs : 8 ≤ s) (hu : 1 ≤ shellU R s)
    (hm : 0 ≤ M) (hM : M ≤ Real.exp (shellU R s)) :
    Real.exp (shellU R s * (s : ℝ)^4) * Real.exp (shellU R s) * (1 + M) *
      decay s R < Real.exp (-shellU R s) := by
  let U := shellU R s
  have hp : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hs' : (8 : ℝ) ≤ s := by exact_mod_cast hs
  have hu' : 1 ≤ U := hu
  have hu0 : 0 < U := by linarith
  have hmul : (R : ℝ) / s = U * (s : ℝ)^5 := by
    unfold U shellU
    field_simp
  have hlog : Real.log (1 + M) ≤ 2 * U := by
    have h1 : 1 ≤ Real.exp U := Real.one_le_exp_iff.mpr hu0.le
    have ha : 1 + M ≤ 2 * Real.exp U := by linarith [show M ≤ Real.exp U from hM]
    have hb := Real.log_le_log (by positivity : 0 < 1 + M) ha
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hb
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h5 : (s : ℝ)^4 + 4 < (s : ℝ)^5 := by
    have h4 : 1 ≤ (s : ℝ)^4 := one_le_pow₀ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hs' (show 0 ≤ (s : ℝ)^4 by positivity)]
  apply gap_of_log (by omega : 0 < s) (by positivity) (Real.exp_pos _)
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_exp, Real.log_exp, hmul]
  change U * (s : ℝ)^4 + U + Real.log (1 + M) - -U < U * (s : ℝ)^5
  linarith [mul_lt_mul_of_pos_left h5 hu0]

end Secondgen.Admission.OZDIAsym.DensityOne

end
