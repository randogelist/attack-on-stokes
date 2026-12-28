import Mathlib

/-!
# Farey denominator certificates

If `a/b < p/q < c/d` and `b*c - a*d = 1`, then `q ≥ b + d` for positive
denominators. The real form transfers that bound to rational representations
of any enclosed real number.
-/

namespace FareyDenominatorCertificate

/-- Adjacent Farey fractions force every strictly intermediate rational
representation to have denominator at least the sum of their denominators.
No coprimality assumption on `p` and `q` is needed. -/
theorem farey_denominator_bound (a b c d p q : ℤ)
    (hb : 0 < b) (hd : 0 < d)
    (hadj : b * c - a * d = 1)
    (hleft : a * q < b * p) (hright : d * p < c * q) :
    b + d ≤ q := by
  let m : ℤ := c * q - d * p
  let n : ℤ := b * p - a * q
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hidentity : q = b * m + d * n := by
    calc
      q = (b * c - a * d) * q := by simp only [hadj, one_mul]
      _ = b * m + d * n := by dsimp [m, n]; ring
  have hbm : b ≤ b * m := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hm (le_of_lt hb)
  have hdn : d ≤ d * n := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hn (le_of_lt hd)
  calc
    b + d ≤ b * m + d * n := add_le_add hbm hdn
    _ = q := hidentity.symm

/-- Transfer a real Farey interval to an integer denominator bound. -/
theorem denominator_bound_real
    (z : ℝ) (a b c d p q : ℤ)
    (hb : 0 < b) (hd : 0 < d)
    (hadj : b * c - a * d = 1)
    (hleft : (a : ℝ) / (b : ℝ) < z)
    (hright : z < (c : ℝ) / (d : ℝ))
    (hrep : z = (p : ℝ) / (q : ℝ))
    (hq : 0 < q) :
    b + d ≤ q := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [hrep] at hleft hright
  have hleftR : (a : ℝ) * (q : ℝ) < (b : ℝ) * (p : ℝ) := by
    simpa only [mul_comm] using
      ((div_lt_div_iff₀ hbR hqR).mp hleft)
  have hrightR : (d : ℝ) * (p : ℝ) < (c : ℝ) * (q : ℝ) := by
    simpa only [mul_comm] using
      ((div_lt_div_iff₀ hqR hdR).mp hright)
  have hleftI : a * q < b * p := by exact_mod_cast hleftR
  have hrightI : d * p < c * q := by exact_mod_cast hrightR
  exact farey_denominator_bound
    a b c d p q hb hd hadj hleftI hrightI

/-- The Farey parents `121/120` and `120/119` give the bound `239`. -/
theorem denominator_ge_239_int (p q : ℤ)
    (hleft : 121 * q < 120 * p) (hright : 119 * p < 120 * q) :
    239 ≤ q := by
  have h := farey_denominator_bound 121 120 120 119 p q
    (by norm_num) (by norm_num) (by norm_num) hleft hright
  norm_num at h
  exact h

/-- A real number in this open interval has no rational representation with
positive denominator below `239`. This is a finite exclusion, not irrationality. -/
theorem denominator_ge_239_real (z : ℝ) (p q : ℤ)
    (hleft : (121 : ℝ) / 120 < z) (hright : z < (120 : ℝ) / 119)
    (hrep : z = (p : ℝ) / (q : ℝ)) (hq : 0 < q) :
    239 ≤ q := by
  exact denominator_bound_real z 121 120 120 119 p q
    (by decide) (by decide) (by decide) hleft hright hrep hq

/-- The explicit five-term sum of reciprocal seventh powers. -/
noncomputable def s5 : ℝ :=
  1 + 1 / 2 ^ 7 + 1 / 3 ^ 7 + 1 / 4 ^ 7 + 1 / 5 ^ 7

/-- Exact rational arithmetic embeds the supplied series enclosure into the
Farey interval. This theorem does not prove the supplied enclosure for zeta(7). -/
theorem s5_enclosure_in_farey_interval (z : ℝ)
    (hleft : s5 < z) (hright : z < s5 + 1 / 93750) :
    (121 : ℝ) / 120 < z ∧ z < (120 : ℝ) / 119 := by
  constructor
  · exact lt_trans (by norm_num [s5] : (121 : ℝ) / 120 < s5) hleft
  · exact lt_trans hright
      (by norm_num [s5] : s5 + 1 / 93750 < (120 : ℝ) / 119)

/-- Conditional receiver for a separately proved analytic series enclosure.
No identification of `z` with zeta(7), and no analytic bound, is supplied here. -/
theorem denominator_ge_239_of_s5_bounds (z : ℝ) (p q : ℤ)
    (hleft : s5 < z) (hright : z < s5 + 1 / 93750)
    (hrep : z = (p : ℝ) / (q : ℝ)) (hq : 0 < q) :
    239 ≤ q := by
  have h := s5_enclosure_in_farey_interval z hleft hright
  exact denominator_ge_239_real z p q h.1 h.2 hrep hq

end FareyDenominatorCertificate
