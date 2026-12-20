import CXFourthConverse.Sharp.Spine.Test

/-!
The finite prefix reduces to natural-number sums.  A prime contributes
the binary logarithm, rounded down, of its 128th power.
-/

set_option autoImplicit false

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

def bits (p : ℕ) : ℕ := if p.Prime then (p^128).log2 else 0

def bitSum (N : ℕ) : ℕ := ∑ p ∈ Finset.range N, (N-p) * bits p

def GoodRow (m : ℕ) : Prop :=
  128000 * 500 * m^8 ≤ 693147 * bitSum (m^4) + 128000 * 917 * m^6

def PrefixCertificate : Prop := ∀ m : ℕ, 6 ≤ m → m < 32 → GoodRow m

private theorem bits_le (p : ℕ) :
    693147 * (bits p : ℝ) ≤ 128000000 * primeWeight p := by
  by_cases hp : p.Prime
  · have hn : p^128 ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hpow : 2^(bits p) ≤ p^128 := by
      rw [bits, if_pos hp, Nat.log2_eq_log_two]
      exact Nat.pow_log_le_self _ hn
    have hc : (2 : ℝ)^(bits p) ≤ (p : ℝ)^128 := by exact_mod_cast hpow
    have hl := Real.log_le_log (by positivity) hc
    rw [Real.log_pow, Real.log_pow] at hl
    have h2 : (693147 : ℝ)/1000000 ≤ Real.log 2 := by
      linarith only [Real.log_two_gt_d9]
    have hi := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (bits p) :
      (0 : ℝ) ≤ bits p)
    rw [primeWeight, if_pos hp]
    norm_num only [Nat.cast_ofNat] at hl
    linarith only [hi, hl]
  · simp [primeWeight, bits, hp]

theorem bitSum_le (N : ℕ) :
    693147 * (bitSum N : ℝ) ≤ 128000000 * logC N := by
  rw [logC_eq_prefix]
  simp only [theta_nat]
  rw [SplitPNT.prefix_total, bitSum, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hpn := (Finset.mem_range.mp hp).le
  have he : (0 : ℝ) ≤ (N : ℝ) - p := sub_nonneg.mpr (Nat.cast_le.mpr hpn)
  rw [Nat.cast_mul, Nat.cast_sub hpn]
  linarith only [mul_le_mul_of_nonneg_left (bits_le p) he]

theorem prefix_of_certificate (h : PrefixCertificate) : Prefix := by
  intro m hm hu
  have hr : (128000 : ℝ) * 500 * (m : ℝ)^8 ≤
      693147 * (bitSum (m^4) : ℝ) + 128000 * 917 * (m : ℝ)^6 := by
    have hw := h m hm hu
    unfold GoodRow at hw
    exact_mod_cast hw
  unfold DeficitLE
  linarith only [hr, bitSum_le (m^4)]

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp
