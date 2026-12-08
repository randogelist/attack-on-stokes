import FactorExtrema
import FactorExtremaMellin
import FactorExtremaPrimeSupport

/-!
# Structural factor-extrema capstone

This file assembles the intrinsic arithmetic layers before any numerical
specialization:

1. least and greatest prime atoms;
2. their complementary least and greatest prime coatoms;
3. greatest-proper-divisor characterization;
4. exact divisor Mellin reflection and kernel gauge;
5. tropical min/max laws on prime support;
6. prime-power collapse of the two prime endpoints.

No computational-compression or selected-number claim is introduced.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema

/-- The complete pointwise structural package for one nontrivial integer. -/
def StructuralFactorPackage (n : ℕ) : Prop :=
  IsLeastPrimeAtom n n.minFac ∧
  IsGreatestPrimeAtom n (maxPrimeFactor n) ∧
  (maxProperFactor n ∈ n.properDivisors ∧
    ∀ d ∈ n.properDivisors, d ≤ maxProperFactor n) ∧
  IsPrimeCoatom n (leastPrimeCoatom n) ∧
  IsPrimeCoatom n (maxProperFactor n) ∧
  Mellin.MellinExtremaDuality n ∧
  (n.minFac = maxPrimeFactor n ↔ IsPrimePow n)

/-- Universal pointwise structural closure. -/
theorem STRUCTURAL_FACTOR_EXTREMA {n : ℕ} (hn : 1 < n) :
    StructuralFactorPackage n := by
  have hproper := MAX_PROPER_FACTOR_CHARACTERIZATION hn
  have hcoatoms := extremal_prime_coatoms hn
  exact ⟨minFac_isLeastPrimeAtom hn,
    maxPrimeFactor_isGreatestPrimeAtom hn,
    hproper,
    hcoatoms.1,
    hcoatoms.2,
    Mellin.MELLIN_EXTREMA_DUALITY (by omega),
    PrimeSupport.MINFAC_EQ_MAX_PRIME_FACTOR_IFF_PRIME_POWER hn⟩

/-- Expanded four-corner arithmetic identities. -/
theorem FACTOR_CORNERS_EXPANDED {n : ℕ} (hn : 1 < n) :
    n.minFac * maxProperFactor n = n ∧
    maxPrimeFactor n * leastPrimeCoatom n = n ∧
    n.minFac ≤ maxPrimeFactor n ∧
    leastPrimeCoatom n ≤ maxProperFactor n := by
  refine ⟨minFac_mul_maxProperFactor n,
    maxPrimeFactor_mul_leastPrimeCoatom hn,
    minFac_le_maxPrimeFactor hn, ?_⟩
  apply (Nat.le_div_iff_mul_le (maxPrimeFactor_prime hn).pos).2
  calc
    leastPrimeCoatom n * maxPrimeFactor n = n := by
      rw [mul_comm]
      exact maxPrimeFactor_mul_leastPrimeCoatom hn
    _ = n.minFac * maxProperFactor n :=
      (minFac_mul_maxProperFactor n).symm
    _ ≤ maxProperFactor n * maxPrimeFactor n :=
      Nat.mul_le_mul_right (maxProperFactor n) (minFac_le_maxPrimeFactor hn)

/-- Global package: pointwise factor geometry plus tropical product laws. -/
def UniversalStructuralFactorTheory : Prop :=
  (∀ n, 1 < n → StructuralFactorPackage n) ∧
  PrimeSupport.TropicalPrimeSupportLaws

/-- Universal structural factor theory. -/
theorem UNIVERSAL_STRUCTURAL_FACTOR_THEORY :
    UniversalStructuralFactorTheory := by
  constructor
  · intro n hn
    exact STRUCTURAL_FACTOR_EXTREMA hn
  · exact PrimeSupport.TROPICAL_PRIME_SUPPORT_LAWS

end FactorExtrema
