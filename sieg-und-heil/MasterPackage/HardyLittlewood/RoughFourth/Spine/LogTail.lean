import Mathlib

/-!
# A uniform logarithmic tail above the roughness cutoff

For fixed j the same threshold in X works for every integer p with
X < p^j. No distribution result about primes is needed.
-/

set_option autoImplicit false
open Filter

namespace MasterPackage.HardyLittlewood.RoughFourth

private theorem log_fifth_le_linear {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ^ 5 ≤ 5 ^ 5 * x := by
  let t := Real.log x / 5
  have hsmall : Real.log x ≤ 5 * Real.exp t := by
    dsimp [t]
    linarith only [Real.add_one_le_exp (Real.log x / 5)]
  have hexp : Real.exp t ^ 5 = x := by
    calc
      Real.exp t ^ 5 = Real.exp t * Real.exp t * Real.exp t * Real.exp t * Real.exp t := by
        ring
      _ = Real.exp (t + t + t + t + t) := by simp only [Real.exp_add]
      _ = Real.exp (Real.log x) := by
        rw [show t + t + t + t + t = Real.log x by dsimp [t]; ring]
      _ = x := Real.exp_log (lt_of_lt_of_le zero_lt_one hx)
  calc
    Real.log x ^ 5 ≤ (5 * Real.exp t) ^ 5 := pow_le_pow_left₀ (Real.log_nonneg hx) hsmall 5
    _ = 5 ^ 5 * x := by rw [mul_pow, hexp]

theorem rough_log_tail (j : ℕ) (hj : 1 ≤ j) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ p : ℕ, X < p ^ j → Real.log (X : ℝ) ^ 4 ≤ ε * (p : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp ((j : ℝ) ^ 5 * 5 ^ 5 / ε))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2 : ℕ)] with X hXN hX
  have hx : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlog := Real.log_pos hx
  have hlarge : Real.exp ((j : ℝ) ^ 5 * 5 ^ 5 / ε) ≤ (X : ℝ) :=
    hN.le.trans (by exact_mod_cast hXN)
  have hscale := Real.log_le_log (Real.exp_pos _) hlarge
  rw [Real.log_exp] at hscale
  have hcoeff := (div_le_iff₀ he).mp hscale
  intro p hXp
  have hp : 1 ≤ p := by
    by_contra! h
    have hz : p = 0 := by omega
    rw [hz, zero_pow (show j ≠ 0 by omega)] at hXp
    omega
  have hpr : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpower : (X : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast hXp.le
  have hcmp := Real.log_le_log (lt_trans zero_lt_one hx) hpower
  rw [Real.log_pow] at hcmp
  have hfifth : Real.log (X : ℝ) ^ 5 ≤ Real.log (X : ℝ) * (ε * (p : ℝ)) := by
    calc
      Real.log (X : ℝ) ^ 5 ≤ ((j : ℝ) * Real.log (p : ℝ)) ^ 5 :=
        pow_le_pow_left₀ hlog.le hcmp 5
      _ = (j : ℝ) ^ 5 * Real.log (p : ℝ) ^ 5 := mul_pow _ _ _
      _ ≤ (j : ℝ) ^ 5 * (5 ^ 5 * (p : ℝ)) :=
        mul_le_mul_of_nonneg_left (log_fifth_le_linear hpr) (by positivity)
      _ = ((j : ℝ) ^ 5 * 5 ^ 5) * (p : ℝ) := by ring
      _ ≤ (Real.log (X : ℝ) * ε) * (p : ℝ) :=
        mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg p)
      _ = _ := mul_assoc _ _ _
  by_contra! hbad
  have hstrict := mul_lt_mul_of_pos_left hbad hlog
  apply (not_lt_of_ge hfifth)
  calc
    Real.log (X : ℝ) * (ε * (p : ℝ)) <
        Real.log (X : ℝ) * Real.log (X : ℝ) ^ 4 := hstrict
    _ = Real.log (X : ℝ) ^ 5 := by ring

end MasterPackage.HardyLittlewood.RoughFourth
