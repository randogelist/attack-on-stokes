import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ConnectedFourthAggregate_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PrimeConnectedFourthDonor_uncompiled
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

set_option autoImplicit false
noncomputable section

open scoped BigOperators ArithmeticFunction.vonMangoldt

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Literal centered-prime atom before centering in the base variable.

For n : Fin X and d : Fin ell this is
  Lambda(X+n+d+1)-1,
so summing d gives the length-ell short-window von-Mangoldt error.
-/
def discretePrimeAtom (X ℓ : ℕ) (n : Fin X) (d : Fin ℓ) : ℝ :=
  ArithmeticFunction.vonMangoldt (X + n.1 + d.1 + 1) - 1

/-- Uniform finite mean of one shift coordinate. -/
def discretePrimeAtomMean (X ℓ : ℕ) (d : Fin ℓ) : ℝ :=
  if hX : X = 0 then 0
  else
    (∑ n : Fin X, discretePrimeAtom X ℓ n d) / (X : ℝ)

/-- Shift atom centered in the base variable. -/
def discretePrimeCenteredAtom
    (X ℓ : ℕ) (n : Fin X) (d : Fin ℓ) : ℝ :=
  discretePrimeAtom X ℓ n d - discretePrimeAtomMean X ℓ d

/-- Centered discrete short-window error at one base point. -/
def discretePrimeWindowCenteredError
    (X ℓ : ℕ) (n : Fin X) : ℝ :=
  finiteRowSum (discretePrimeCenteredAtom X ℓ) n

/--
One literal signed four-shift connected coordinate for the actual
von-Mangoldt sequence, with all averaging denominators cleared.
-/
def discretePrimeConnectedFourthAggregate (X ℓ : ℕ) : ℝ :=
  finiteConnectedFourAggregate (discretePrimeCenteredAtom X ℓ)

/-- Denominator-cleared fourth cumulant of the centered discrete window. -/
def discretePrimeFourthCumulantNumerator (X ℓ : ℕ) : ℝ :=
  finiteRowFourthCumulantNumerator (discretePrimeCenteredAtom X ℓ)

/--
Exact aggregate/cumulant identity for the actual von-Mangoldt atoms.
No Hardy--Littlewood or asymptotic input occurs.
-/
theorem discretePrimeConnectedFourthAggregate_eq_cumulantNumerator
    (X ℓ : ℕ) :
    discretePrimeConnectedFourthAggregate X ℓ =
      discretePrimeFourthCumulantNumerator X ℓ := by
  exact finiteConnectedFourAggregate_eq_cumulantNumerator
    (discretePrimeCenteredAtom X ℓ)

/--
Normalized discrete fourth cumulant.  For X>0 this is exactly

  E S^4 - 3(E S^2)^2

for the uniform base point n in [X,2X).
-/
def discretePrimeFourthCumulant (X ℓ : ℕ) : ℝ :=
  if X = 0 then 0
  else
    discretePrimeFourthCumulantNumerator X ℓ / (X : ℝ) ^ 2

/-- The normalized cumulant is the normalized signed connected aggregate. -/
theorem discretePrimeFourthCumulant_eq_connectedAggregate
    {X ℓ : ℕ} (hX : X ≠ 0) :
    discretePrimeFourthCumulant X ℓ =
      discretePrimeConnectedFourthAggregate X ℓ / (X : ℝ) ^ 2 := by
  rw [discretePrimeFourthCumulant, if_neg hX,
    ← discretePrimeConnectedFourthAggregate_eq_cumulantNumerator]

/--
Exact finite mean-zero property of each centered shift coordinate.
-/
theorem discretePrimeCenteredAtom_sum_zero
    {X ℓ : ℕ} (hX : X ≠ 0) (d : Fin ℓ) :
    ∑ n : Fin X, discretePrimeCenteredAtom X ℓ n d = 0 := by
  unfold discretePrimeCenteredAtom discretePrimeAtomMean
  rw [dif_neg hX]
  have hcast : (X : ℝ) ≠ 0 := by exact_mod_cast hX
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  field_simp [hcast]

/--
Exact identity between the centered row sum and centering the raw window sum.
-/
theorem discretePrimeWindowCenteredError_eq
    {X ℓ : ℕ} (n : Fin X) :
    discretePrimeWindowCenteredError X ℓ n =
      (∑ d : Fin ℓ, discretePrimeAtom X ℓ n d) -
        ∑ d : Fin ℓ, discretePrimeAtomMean X ℓ d := by
  unfold discretePrimeWindowCenteredError finiteRowSum
    discretePrimeCenteredAtom
  exact Finset.sum_sub_distrib

/--
The only remaining normalization bridge on the prime side.

For positive integer X, the continuous interval-average cumulant built from
Chebyshev.psi on [X,2X] should equal the discrete cumulant above, up to the
explicit endpoint convention already used in the Li_102/Li_103 derivation.
This is a theoremic transport target, not a research assumption.
-/
def DiscreteContinuousPrimeCumulantIdentification : Prop :=
  ∀ X ℓ : ℕ, 1 ≤ X → 1 ≤ ℓ →
    primeWindowFourthCumulant (X : ℝ) ℓ =
      discretePrimeFourthCumulant X ℓ

/--
Master-style aggregate research endpoint on the literal discrete coordinate.

This is the arithmetic form that must be estimated with sign preserved;
individual four-shift absolute error bounds are deliberately absent.
-/
def DiscretePrimeConnectedFourthFlexibleLogSaving : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ C₀ : ℝ, 0 < C₀ →
      ∃ C : ℝ, 0 ≤ C ∧
        ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
          ∀ ℓ : ℕ, 1 ≤ ℓ →
            (X : ℝ) ^ (1 / 10 : ℝ) ≤ (ℓ : ℝ) →
            (ℓ : ℝ) ≤ C₀ * (X : ℝ) /
              Real.log (Real.log (X : ℝ)) →
            max 0 (discretePrimeConnectedFourthAggregate X ℓ) ≤
              C * (X : ℝ) ^ 3 * (ℓ : ℝ) /
                (primeFourthLogWeight (X : ℝ) ℓ) ^ (4 + δ)

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
