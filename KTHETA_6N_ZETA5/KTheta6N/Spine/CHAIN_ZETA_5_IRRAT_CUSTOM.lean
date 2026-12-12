import KTheta6N.Spine.Small
import KTheta6N.Spine.Middle
import KTheta6N.Spine.High
import KTheta6N.Spine.PrimeSum
import KTheta6N.Spine.SmallPrimeBridge
import KTheta6N.Spine.Arch

/-!
Frozen KTheta custom irrationality chain: conditional input assembly.

This candidate file DOES NOT prove the frozen inputs. The four local-prime
bounds, two real analytic bounds, two prime-band rates, and the small prime-mass bound appear as
explicit theorem arguments. Proving this conditional theorem or compiling
this file cannot be used as evidence of an unconditional irrationality
proof. No new axiom, proof admission, or native computation is introduced.
Prepared for external native Windows Lean 4.33.0; not run locally.
-/

open Filter
open scoped BigOperators

noncomputable section
namespace KTheta.CustomChain

/-- Coefficient estimate in the exact frozen middle band. -/
def MiddleCoefficients : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → n < 108*p → p ≤ 3*n → ∀ i : ℕ,
    (Family.F n).coeff i = 0 ∨
      Normalization.Profile.L n p ≤ padicValRat p ((Family.F n).coeff i)

/-- Coefficient estimate in the exact frozen high band. -/
def HighCoefficients : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 3*n < p → p ≤ 12*n → ∀ i : ℕ,
    (Family.F n).coeff i = 0 ∨
      Normalization.Profile.L n p ≤ padicValRat p ((Family.F n).coeff i)

/-- Essential denominator-support assertion beyond the prime product. -/
def TailCoefficients : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 12*n < p → ∀ i : ℕ,
    (Family.F n).coeff i = 0 ∨ 0 ≤ padicValRat p ((Family.F n).coeff i)

/-- The four explicit ranges imply the exact LocalBounds premise. None of
these local coefficient estimates is proved by this assembly theorem. -/
theorem localBounds_of_four_ranges
    (hs : CustomSmall.FrozenSmallCoefficientBound)
    (hm : MiddleCoefficients)
    (hh : HighCoefficients)
    (ht : TailCoefficients) :
    ∀ᶠ n : ℕ in atTop,
      Normalization.LocalBounds (Family.F n) (Finset.range (12*n+1))
        (Normalization.Profile.L n) := by
  filter_upwards [hs, hm, hh, ht] with n hsn hmn hhn htn
  intro p hp i
  by_cases h12 : p ≤ 12*n
  · have hmem : p ∈ Finset.range (12*n+1) := Finset.mem_range.mpr (by omega)
    simp only [if_pos hmem]
    by_cases hsmall : 108*p ≤ n
    · exact hsn p hp hsmall i
    · by_cases hmiddle : p ≤ 3*n
      · exact hmn p hp (by omega) hmiddle i
      · exact hhn p hp (by omega) h12 i
  · have hmem : p ∉ Finset.range (12*n+1) := by
      simp only [Finset.mem_range]
      omega
    simp only [if_neg hmem]
    exact htn p hp (by omega) i

/-- CONDITIONAL ROOT. The nine named arguments are the current mathematical
frontier; the theorem has not been compiled or audited in this package. -/
theorem irrational_actual_of_custom_inputs
    (hsmall : CustomSmall.FrozenSmallCoefficientBound)
    (hmiddle : MiddleCoefficients)
    (hhigh : HighCoefficients)
    (htail : TailCoefficients)
    (M I : ℝ)
    (hcap : Arch.FrozenPotentialCap M I)
    (hconfig : Arch.FrozenConfigurationBound M I)
    (hprimeMass : Stage2.SmallCore.PrimeMassUpper)
    (hmiddleRate : RateLower CustomPrimeSum.middle (-(86421/50000 : ℝ)))
    (hhighRate : RateLower CustomPrimeSum.high (-(145/4 : ℝ))) :
    Irrational (riemannZeta (5 : ℂ)).re := by
  exact CustomPrimeSum.irrational_actual_of_band_rates
    (localBounds_of_four_ranges hsmall hmiddle hhigh htail)
    (Arch.rawRate_from_frozen_bounds M I hcap hconfig)
    (CustomSmallPrimeBridge.smallRate_of_primeMass hprimeMass) hmiddleRate hhighRate

end KTheta.CustomChain
end
