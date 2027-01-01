-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Stack
public import R7Descent.Paths.Two

/-! Uniform octave bounds for paths ending high, and for a final change in trit precision. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide

open scoped Classical

variable {a n m p b k : ℕ}

theorem octave_sum {f : ℕ → ℝ} {R : ℝ} (hd : 3 ^ n ∣ a)
    (h : ∀ b : ℕ, a ≤ b → 3 ^ n ∣ b → ∑ x ∈ Ico b (2 * b), f x ≤ R) (p : ℕ) :
    ∑ x ∈ Ico a (2 ^ p * a), f x ≤ (p : ℝ) * R := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h1 : a ≤ 2 ^ p * a := Nat.le_mul_of_pos_left _ (by positivity)
    have hd' := dvd_mul_of_dvd_right hd (2 ^ p)
    rw [pow_succ', mul_assoc, ← sum_Ico_consecutive _ h1 (by omega),
      Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih (h _ h1 hd')

def largeCount (k x : ℕ) : Prop := 72 * k < oddCount x (128 * k)

theorem rare_octave (big : 2 ^ 40 ≤ k) (hb : 0 < b) (hd : 3 ^ (k ^ 2) ∣ b) :
    ∑ x ∈ Ico b (2 * b), (if largeCount k x then rho (k ^ 2) x / (x : ℝ) else 0) ≤
      2000 / ((k ^ 2 : ℕ) : ℝ) ^ 2 := by
  let S := (Ico b (2 * b)).filter (largeCount k)
  let d := Nat.log 2 (2 * b) + 1
  have hi : 2 * b < 2 ^ d := Nat.lt_pow_succ_log_self (by decide) _
  have hu : 2 ^ d ≤ 4 * b := by
    have hh := Nat.pow_log_le_self 2 (by positivity : 2 * b ≠ 0)
    unfold d
    rw [pow_succ]
    omega
  have hn : 128 * k ≤ d := by
    have hk : 128 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k (by omega)
    have pow : 2 ^ (k ^ 2) ≤ b :=
      (Nat.pow_le_pow_left (by decide) _).trans (Nat.le_of_dvd hb hd)
    exact hk.trans ((Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (pow.trans (by omega)))
  have hS : S ⊆ range (2 ^ d) :=
    fun x hx => mem_range.mpr ((mem_Ico.mp (mem_filter.mp hx).1).2.trans hi)
  have hc := many_odds big hn hS (fun _ hx => (mem_filter.mp hx).2)
  have he : (S.card : ℝ) * ((k ^ 2 : ℕ) : ℝ) ^ 8 ≤ 144 * b := by
    push_cast
    rw [← pow_mul]
    exact hc.trans (by exact_mod_cast (show 2 ^ d ≤ 144 * b by omega))
  have hs : S ⊆ Ico b (18 * b) := by
    intro x hx
    obtain ⟨l, u⟩ := mem_Ico.mp (mem_filter.mp hx).1
    exact mem_Ico.mpr ⟨l, by omega⟩
  rw [← sum_filter]
  calc
    _ ≤ ∑ x ∈ S, rho (k ^ 2) x / (b : ℝ) := by
      refine sum_le_sum fun x hx => div_le_div_of_nonneg_left (rho_nn ..) (by positivity) ?_
      exact Nat.cast_le.mpr (mem_Ico.mp (hs hx)).1
    _ ≤ _ := by
      rw [← sum_div, div_le_iff₀ (by positivity), mul_comm]
      exact rare_weight (show 0 < k ^ 2 from pow_pos (by omega) _) hd hs he

theorem trit_octave (ha : 0 < a) (hd : 3 ^ n ∣ a) (hm : 92000 ≤ m) (mn : m ≤ n) :
    ∑ x ∈ Ico a (2 * a), |rho m x - rho n x| / x ≤ 1500000 / (m : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ x ∈ Ico a (2 * a), |rho n x - rho m x| / a := by
      refine sum_le_sum fun x hx => ?_
      rw [abs_sub_comm]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (Nat.cast_le.mpr (mem_Ico.mp hx).1)
    _ ≤ _ := by
      rw [← sum_div, dist_sum mn (by omega) hd (dvd_mul_of_dvd_right hd _)]
      refine le_trans ?_ (full_band hm mn)
      apply le_of_eq
      push_cast
      field_simp
      ring

end CollatzLocal.Power
end
