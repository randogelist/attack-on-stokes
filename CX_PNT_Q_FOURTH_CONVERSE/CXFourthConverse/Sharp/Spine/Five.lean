import CXFourthConverse.Sharp.Spine.Test

/-!
The comparison at m = 5 is reduced to a 261110-bit product bound.
The log-ratio comparison uses just one pair of relatively small powers.
-/

set_option autoImplicit false

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

def FiveBound : Prop := primeProduct 625 < 2^261110

private theorem ratio_bound :
    214 * Real.log 2 < 1000 * Real.log (1 + 4 / (5 : ℝ)^2) := by
  have hn : (2 : ℕ)^214 * 25^1000 < 29^1000 := by decide +kernel
  have hr : (2 : ℝ)^214 * 25^1000 < 29^1000 := by exact_mod_cast hn
  have hl := Real.log_lt_log (by positivity) hr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  rw [show (1 : ℝ) + 4 / 5^2 = 29 / 25 by norm_num,
    Real.log_div (by norm_num) (by norm_num)]
  linarith only [hl]

private theorem small_log_of_cap {P : ℕ} (hP : 0 < P) (h : P < 2^261110) :
    Real.log (P : ℝ) < (5 : ℝ)^10 / 8 * Real.log (1 + 4 / (5 : ℝ)^2) := by
  have hc : (P : ℝ) < (2 : ℝ)^261110 := by exact_mod_cast h
  have hl := Real.log_lt_log (Nat.cast_pos.mpr hP) hc
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hl, ratio_bound, Real.log_pos (by norm_num : (1 : ℝ) < 2)]

theorem fail_five_of_bound (h : FiveBound) : ¬Test 5 := by
  have hP : 0 < primeProduct 625 := by
    unfold primeProduct
    apply Finset.prod_pos
    intro p _
    split_ifs with hp
    · exact pow_pos hp.pos _
    · exact Nat.zero_lt_one
  have hlt := small_log_of_cap hP h
  intro htest
  have hh := (test_iff 5 (by decide)).mp htest
  rw [show (5 : ℕ)^4 = 625 by decide, logC, Nat.cast_ofNat] at hh
  exact (not_lt_of_ge hlt.le) hh

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp
