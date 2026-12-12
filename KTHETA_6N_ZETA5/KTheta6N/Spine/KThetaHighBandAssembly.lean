import KTheta6N.Spine.KThetaHighBandArithmetic
import KTheta6N.Spine.P2High

/-! Independent endpoint signatures for the exact high-prime raw determinant.
The four band inputs are explicit hypotheses; no p-adic band estimate or
`HighCoefficients` is asserted without them. Uncompiled Lean candidate. -/

open Filter

namespace KTheta.HighBandAssembly

/-- Each band concerns the actual determinant and exact frozen high charge. -/
def RawDepth (n p : ℕ) : Prop :=
  Apery.GV p (Family.delta n) (Normalization.Profile.highRaw n p : ℚ)

def FirstBand : Prop :=
  ∀ n p : ℕ, 2 ≤ n → p.Prime → 3*n < p → p ≤ 4*n → RawDepth n p

def SecondBand : Prop :=
  ∀ n p : ℕ, 2 ≤ n → p.Prime → 4*n < p → 3*p ≤ 16*n → RawDepth n p

def ThirdBand : Prop :=
  ∀ n p : ℕ, 2 ≤ n → p.Prime → 16*n < 3*p → p ≤ 8*n → RawDepth n p

def FinalBand : Prop :=
  ∀ n p : ℕ, 2 ≤ n → p.Prime → 8*n < p → p ≤ 12*n → RawDepth n p

/-- Disjoint band hypotheses cover exactly the prime window consumed by the
existing transfer theorem. This proves only the displayed implication. -/
theorem highCoefficients_of_band_depths
    (hfirst : FirstBand) (hsecond : SecondBand)
    (hthird : ThirdBand) (hfinal : FinalBand) :
    CustomChain.HighCoefficients := by
  apply P2High.high_coefficients_of_raw
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  intro p hp h3 h12
  by_cases h4 : p ≤ 4*n
  · exact hfirst n p hn hp h3 h4
  · have h4' : 4*n < p := Nat.lt_of_not_ge h4
    by_cases h16 : 3*p ≤ 16*n
    · exact hsecond n p hn hp h4' h16
    · have h16' : 16*n < 3*p := Nat.lt_of_not_ge h16
      by_cases h8 : p ≤ 8*n
      · exact hthird n p hn hp h16' h8
      · exact hfinal n p hn hp (Nat.lt_of_not_ge h8) h12

end KTheta.HighBandAssembly
