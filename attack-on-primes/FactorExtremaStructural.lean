import DivisorComplement
import FactorExtrema
import FactorExtremaCoatomLaws
import FactorExtremaDivisorProduct
import FactorExtremaExponentBox
import FactorExtremaGibbs
import FactorExtremaLattice
import FactorExtremaMellin
import FactorExtremaMoments
import FactorExtremaOrbit
import FactorExtremaPrimeSupport
import FactorExtremaRank
import FactorExtremaRankTwo
import FactorExtremaStripping

/-!
# Structural factor-extrema capstone

This file assembles the intrinsic arithmetic layers before any numerical
specialization:

1. divisor-complement self-duality;
2. square/fixed-point orbit structure;
3. divisor-count parity and product identities;
4. divisor/exponent-box equivalence;
5. divisibility/gcd/lcm lattice coordinates;
6. least and greatest prime atoms;
7. their complementary least and greatest prime coatoms;
8. greatest-proper-divisor characterization;
9. rank reversal and palindromy of divisor slices;
10. rank-two equality characterization for extremal prime factors;
11. canonical ascending and descending prime stripping;
12. exact divisor Mellin reflection and kernel gauge;
13. measure-level Gibbs reflection under complementation;
14. centered-moment, variance, and entropy reflection;
15. tropical min/max laws on prime support;
16. scaled tropical max/min laws on prime coatoms;
17. prime-power collapse of the two prime endpoints.

No computational-compression or selected-number claim is introduced.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema

/-- The complete pointwise structural package for one nontrivial integer. -/
def StructuralFactorPackage (n : ℕ) : Prop :=
  DivisorComplement.DivisorSelfDuality n ∧
  DivisorComplement.ComplementOrbitStructure n ∧
  DivisorProduct.DivisorOrbitArithmetic n ∧
  ExponentBox.DivisorExponentBoxStructure n ∧
  DivisorLattice.DivisorLatticeCoordinateStructure n ∧
  IsLeastPrimeAtom n n.minFac ∧
  IsGreatestPrimeAtom n (maxPrimeFactor n) ∧
  (maxProperFactor n ∈ n.properDivisors ∧
    ∀ d ∈ n.properDivisors, d ≤ maxProperFactor n) ∧
  IsPrimeCoatom n (leastPrimeCoatom n) ∧
  IsPrimeCoatom n (maxProperFactor n) ∧
  Rank.RankPalindromic n ∧
  RankTwo.RankTwoExtremaPackage n ∧
  Stripping.CanonicalStrippingPackage n ∧
  Mellin.MellinExtremaDuality n ∧
  Mellin.GibbsComplementDuality n ∧
  Mellin.MomentEntropyDuality n ∧
  (n.minFac = maxPrimeFactor n ↔ IsPrimePow n)

/-- Universal pointwise structural closure. -/
theorem STRUCTURAL_FACTOR_EXTREMA {n : ℕ} (hn : 1 < n) :
    StructuralFactorPackage n := by
  have hproper := MAX_PROPER_FACTOR_CHARACTERIZATION hn
  have hcoatoms := extremal_prime_coatoms hn
  exact ⟨DivisorComplement.DIVISOR_COMPLEMENT_SELF_DUALITY (by omega),
    DivisorComplement.COMPLEMENT_ORBIT_STRUCTURE (by omega),
    DivisorProduct.DIVISOR_ORBIT_ARITHMETIC (by omega),
    ExponentBox.DIVISOR_EXPONENT_BOX_STRUCTURE (by omega),
    DivisorLattice.DIVISOR_LATTICE_COORDINATE_STRUCTURE (by omega),
    minFac_isLeastPrimeAtom hn,
    maxPrimeFactor_isGreatestPrimeAtom hn,
    hproper,
    hcoatoms.1,
    hcoatoms.2,
    Rank.DIVISOR_RANK_PALINDROMY (by omega),
    RankTwo.RANK_TWO_EXTREMA_PACKAGE hn,
    Stripping.CANONICAL_STRIPPING_PACKAGE hn,
    Mellin.MELLIN_EXTREMA_DUALITY (by omega),
    Mellin.GIBBS_COMPLEMENT_DUALITY (by omega),
    Mellin.MOMENT_ENTROPY_DUALITY (by omega),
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
  unfold maxProperFactor
  apply (Nat.le_div_iff_mul_le (Nat.minFac_pos n)).2
  calc
    leastPrimeCoatom n * n.minFac ≤
        leastPrimeCoatom n * maxPrimeFactor n :=
      Nat.mul_le_mul_left (leastPrimeCoatom n) (minFac_le_maxPrimeFactor hn)
    _ = n := by
      rw [mul_comm]
      exact maxPrimeFactor_mul_leastPrimeCoatom hn

/-- Global package: pointwise geometry plus atom and coatom product laws. -/
def UniversalStructuralFactorTheory : Prop :=
  (∀ n, 1 < n → StructuralFactorPackage n) ∧
  PrimeSupport.TropicalPrimeSupportLaws ∧
  CoatomLaws.TropicalCoatomLaws

/-- Universal structural factor theory. -/
theorem UNIVERSAL_STRUCTURAL_FACTOR_THEORY :
    UniversalStructuralFactorTheory := by
  refine ⟨?_, PrimeSupport.TROPICAL_PRIME_SUPPORT_LAWS,
    CoatomLaws.TROPICAL_COATOM_LAWS⟩
  intro n hn
  exact STRUCTURAL_FACTOR_EXTREMA hn

end FactorExtrema
