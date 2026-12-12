import KTheta6N.Spine.RawWindow
import KTheta6N.Spine.Terminal

/-!
The original raw witness has the same truth value after discarding all
primes at least 7n. This uses the determinant bound at the given index,
independently of the eventual threshold of the signed multiplier.
-/
open KTheta Filter
namespace KTheta6N

def BadBelowSeven (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 3*n < p ∧ p < 7*n ∧
    ∃ i : ℕ, i ≤ 6*n ∧ (Family.delta n).coeff i ≠ 0 ∧
      padicValRat p ((Family.delta n).coeff i) < highOffset n p

theorem badPrimeAt_iff_below_seven {n : ℕ} (hn : 2 ≤ n) :
    BadPrimeAt n ↔ BadBelowSeven n := by
  constructor
  · rintro ⟨p, hp, h3, h8, i, hi, hne, hlt⟩
    refine ⟨p, hp, h3, ?_, i, hi, hne, hlt⟩
    by_contra h
    letI : Fact p.Prime := ⟨hp⟩
    have hv := terminal_raw_depth n p hn (not_lt.mp h) h8 i
    have hraw : (Normalization.Profile.highRaw n p : ℚ) ≤
        (padicValRat p ((Family.delta n).coeff i) : ℚ) :=
      hv.resolve_left hne
    rw [highOffset_profile] at hlt
    apply (not_lt_of_ge hraw)
    exact_mod_cast hlt
  · rintro ⟨p, hp, h3, h7, i, hi, hne, hlt⟩
    exact ⟨p, hp, h3, by omega, i, hi, hne, hlt⟩

theorem integerLift_iff_no_bad_below_seven :
    ∀ᶠ n : ℕ in atTop, IntegerLiftAt n ↔ ¬ BadBelowSeven n := by
  filter_upwards [integerLift_iff_no_bad, eventually_ge_atTop (2 : ℕ)]
    with n he hn
  exact he.trans (not_congr (badPrimeAt_iff_below_seven hn))

theorem cofinal_raw_of_below_seven
    (hgood : ∀ N : ℕ, ∃ n ≥ N, ¬ BadBelowSeven n) :
    ∀ N : ℕ, ∃ n ≥ N, ¬ BadPrimeAt n := by
  intro N
  obtain ⟨n, hn, h⟩ := hgood (max N 2)
  have h2 : 2 ≤ n := (le_max_right N 2).trans hn
  exact ⟨n, (le_max_left N 2).trans hn, fun hb =>
    h ((badPrimeAt_iff_below_seven h2).mp hb)⟩

end KTheta6N

#print axioms KTheta6N.badPrimeAt_iff_below_seven
#print axioms KTheta6N.integerLift_iff_no_bad_below_seven
