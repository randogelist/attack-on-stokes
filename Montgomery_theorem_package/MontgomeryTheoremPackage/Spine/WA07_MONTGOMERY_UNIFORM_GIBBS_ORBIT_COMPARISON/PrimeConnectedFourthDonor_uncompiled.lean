import MontgomeryTheoremPackage.Spine.Core
import Mathlib.NumberTheory.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalAverage

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Actual Chebyshev/von-Mangoldt short-window error. -/
def primeWindowError (ℓ : ℕ) (x : ℝ) : ℝ :=
  Chebyshev.psi (x + ℓ) - Chebyshev.psi x - ℓ

/-- Mean of the actual short-window error on [X,2X]. -/
def primeWindowMean (X : ℝ) (ℓ : ℕ) : ℝ :=
  ⨍ x in X..(2 * X), primeWindowError ℓ x

/-- Centered actual short-window error. -/
def primeWindowCenteredError (X : ℝ) (ℓ : ℕ) (x : ℝ) : ℝ :=
  primeWindowError ℓ x - primeWindowMean X ℓ

/-- Centered variance on [X,2X]. -/
def primeWindowVariance (X : ℝ) (ℓ : ℕ) : ℝ :=
  ⨍ x in X..(2 * X), (primeWindowCenteredError X ℓ x) ^ 2

/-- Centered fourth moment on [X,2X]. -/
def primeWindowCenteredFourth (X : ℝ) (ℓ : ℕ) : ℝ :=
  ⨍ x in X..(2 * X), (primeWindowCenteredError X ℓ x) ^ 4

/--
Actual fourth cumulant of the centered von-Mangoldt short-window error.
Negative values are favorable for the WA07 upper receiver.
-/
def primeWindowFourthCumulant (X : ℝ) (ℓ : ℕ) : ℝ :=
  primeWindowCenteredFourth X ℓ -
    3 * (primeWindowVariance X ℓ) ^ 2

/-- Positive part of the actual fourth cumulant. -/
def primeWindowFourthCumulantPos (X : ℝ) (ℓ : ℕ) : ℝ :=
  max 0 (primeWindowFourthCumulant X ℓ)

/--
Logarithmic transition weight used by the optimized WA07-H4 donor.
The harmless outer max keeps the denominator positive before the asymptotic
range is entered.
-/
def primeFourthLogWeight (X : ℝ) (ℓ : ℕ) : ℝ :=
  max 1 (Real.log (2 * X / (ℓ : ℝ)))

/--
Exact prime-side research donor for the optimized fixed-fourth WA07 route.

For every fixed moving-window constant C0, the positive connected fourth
cumulant has the X*ell / log^(5+delta) saving uniformly on the registered
transition range. Constants may depend on C0 but delta is fixed globally.
-/
def PrimeConnectedFourthLogSaving : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ C₀ : ℝ, 0 < C₀ →
      ∃ C : ℝ, 0 ≤ C ∧
        ∃ X₀ : ℝ, 0 < X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
            ∀ ℓ : ℕ, 1 ≤ ℓ →
              X ^ (1 / 10 : ℝ) ≤ (ℓ : ℝ) →
              (ℓ : ℝ) ≤ C₀ * X / Real.log (Real.log X) →
              primeWindowFourthCumulantPos X ℓ ≤
                C * X * (ℓ : ℝ) /
                  (primeFourthLogWeight X ℓ) ^ (5 + δ)

/--
A fixed-delta specialization is convenient when a downstream Gevrey index and
transport loss have already been chosen.
-/
def PrimeConnectedFourthLogSavingAt (δ : ℝ) : Prop :=
  0 < δ ∧
    ∀ C₀ : ℝ, 0 < C₀ →
      ∃ C : ℝ, 0 ≤ C ∧
        ∃ X₀ : ℝ, 0 < X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
            ∀ ℓ : ℕ, 1 ≤ ℓ →
              X ^ (1 / 10 : ℝ) ≤ (ℓ : ℝ) →
              (ℓ : ℝ) ≤ C₀ * X / Real.log (Real.log X) →
              primeWindowFourthCumulantPos X ℓ ≤
                C * X * (ℓ : ℝ) /
                  (primeFourthLogWeight X ℓ) ^ (5 + δ)

theorem primeConnectedFourthLogSaving_iff_existsAt :
    PrimeConnectedFourthLogSaving ↔
      ∃ δ : ℝ, PrimeConnectedFourthLogSavingAt δ := by
  rfl

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
