import KTheta6N.Spine.LMiddleResidues

/-!
# Local coefficient bounds for the fixed 6n family

The one import reaches the frozen small, middle and tail proofs. The
equivalence is pointwise for all sufficiently large indices, so it also
applies along a cofinal set of indices. No high-prime estimate is assumed
in deriving the equivalence.
-/

open Filter KTheta

namespace KTheta6N

theorem smallCoefficients : CustomSmall.FrozenSmallCoefficientBound :=
  KTheta.Frontier.frozenSmall

theorem middleCoefficients : CustomChain.MiddleCoefficients :=
  KTheta.Large.MiddleResidues.middleCoefficients

theorem tailCoefficients : CustomChain.TailCoefficients :=
  KTheta.TailNext.Assembly.tailCoefficients

/-- The outstanding coefficient condition at a single index. -/
def HighAt (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 3 * n < p → p ≤ 12 * n → ∀ i : ℕ,
    (Family.F n).coeff i = 0 ∨
      Normalization.Profile.L n p ≤ padicValRat p ((Family.F n).coeff i)

/-- The integer lift uses the prescribed multiplier, including its sign
convention for positive local exponents. -/
def IntegerLiftAt (n : ℕ) : Prop :=
  ∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) =
    Polynomial.C (Normalization.Profile.multiplier n) * Family.F n

theorem localBounds_iff_highAt :
    ∀ᶠ n : ℕ in atTop,
      Normalization.LocalBounds (Family.F n) (Finset.range (12 * n + 1))
        (Normalization.Profile.L n) ↔ HighAt n := by
  filter_upwards [smallCoefficients, middleCoefficients, tailCoefficients]
    with n hs hm ht
  constructor
  · intro h p hp _hlo hhi i
    have hmem : p ∈ Finset.range (12 * n + 1) := Finset.mem_range.mpr (by omega)
    simpa only [if_pos hmem] using h p hp i
  · intro hh p hp i
    by_cases hhi : p ≤ 12 * n
    · have hmem : p ∈ Finset.range (12 * n + 1) := Finset.mem_range.mpr (by omega)
      simp only [if_pos hmem]
      by_cases hsmall : 108 * p ≤ n
      · exact hs p hp hsmall i
      by_cases hmiddle : p ≤ 3 * n
      · exact hm p hp (by omega) hmiddle i
      exact hh p hp (by omega) hhi i
    · have hmem : p ∉ Finset.range (12 * n + 1) := by
        simp only [Finset.mem_range]
        omega
      simp only [if_neg hmem]
      exact ht p hp (by omega) i

theorem integerLift_iff_highAt :
    ∀ᶠ n : ℕ in atTop, IntegerLiftAt n ↔ HighAt n := by
  filter_upwards [localBounds_iff_highAt] with n hn
  exact (Normalization.integral_normalizer_iff (Family.F n)
    (Finset.range (12 * n + 1)) (Normalization.Profile.L n)).trans hn

theorem integerLift_iff_highCoefficients :
    (∀ᶠ n : ℕ in atTop, IntegerLiftAt n) ↔ CustomChain.HighCoefficients := by
  constructor
  · intro h
    filter_upwards [h, integerLift_iff_highAt] with n hn he
    exact he.mp hn
  · intro h
    filter_upwards [h, integerLift_iff_highAt] with n hn he
    exact he.mpr hn

theorem localBounds_of_highCoefficients (hhigh : CustomChain.HighCoefficients) :
    ∀ᶠ n : ℕ in atTop,
      Normalization.LocalBounds (Family.F n) (Finset.range (12 * n + 1))
        (Normalization.Profile.L n) :=
  CustomChain.localBounds_of_four_ranges smallCoefficients middleCoefficients
    hhigh tailCoefficients

end KTheta6N
