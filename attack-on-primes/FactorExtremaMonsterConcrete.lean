import FactorExtremaMonsterSpine

/-!
# Concrete factor-extrema Monster theorem

This module gives the five abstract gates in `FactorExtremaMonsterSpine` one
exact arithmetic meaning and discharges all five from the existing
factor-extrema theory.

The concrete contract is:

1. least-prime peeling removes `Nat.minFac n`, lowers `Ω` by one, and subtracts
   its factorization coordinate;
2. greatest-prime peeling removes `maxPrimeFactor n` with the dual identities;
3. multiplicative bounded descent means the tropical atom/coatom product laws
   together with finite canonical stripping paths of length `Ω n`;
4. the arithmetic-geometric spectral gate is the exact Mellin, Gibbs, moment,
   variance, and entropy reflection package;
5. explicit collapse consists of prime-power endpoint collapse, zero
   prime-support width, and the rank-two extremal-product criterion.

No theorem-equivalent assumption, free assembly map, selected integer, or
computational-compression premise is introduced.  The name “bounded descent”
is used in the discrete sense recorded above: the ordered stripping paths are
finite and have exactly `Ω n` steps.

The public declaration `FactorExtrema.Monster.MONSTER_THEOREM` is the
unconditional concrete package.  The generic typeclass receiver remains
available as `MONSTER_THEOREM_FROM_GATES`.

Prepared source is not a native work pass or final certification.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster

/-- Exact least-prime peeling contract. -/
def LeastPrimePeelStatement (n : ℕ) : Prop :=
  ∀ hn : 1 < n,
    n.minFac.Prime ∧
    n.minFac * maxProperFactor n = n ∧
    maxProperFactor n < n ∧
    (maxProperFactor n).factorization =
      n.factorization - Finsupp.single n.minFac 1 ∧
    Ω (maxProperFactor n) = Ω n - 1

/-- Exact greatest-prime peeling contract. -/
def GreatestPrimePeelStatement (n : ℕ) : Prop :=
  ∀ hn : 1 < n,
    (maxPrimeFactor n).Prime ∧
    maxPrimeFactor n * leastPrimeCoatom n = n ∧
    leastPrimeCoatom n < n ∧
    (leastPrimeCoatom n).factorization =
      n.factorization - Finsupp.single (maxPrimeFactor n) 1 ∧
    Ω (leastPrimeCoatom n) = Ω n - 1

/-- Concrete discrete multiplicative bounded-descent contract.

The universal tropical multiplication laws control the two prime-support
endpoints and their complementary coatoms.  For the selected integer, the
canonical stripping package gives two monotone ordered factorizations, each
with exactly `Ω n` steps. -/
def MultiplicativeBVDescentStatement (n : ℕ) : Prop :=
  PrimeSupport.TropicalPrimeSupportLaws ∧
  CoatomLaws.TropicalCoatomLaws ∧
  (∀ hn : 1 < n, Stripping.CanonicalStrippingPackage n)

/-- Concrete arithmetic-geometric spectral contract. -/
def ArithmeticGeometrySpectralStatement (n : ℕ) : Prop :=
  ∀ hn : 0 < n,
    Mellin.MellinExtremaDuality n ∧
    Mellin.GibbsComplementDuality n ∧
    Mellin.MomentEntropyDuality n

/-- Concrete terminal collapse contract.

The first two equivalences identify one-point prime support algebraically and
geometrically.  The final implication identifies the rank-two collapse of the
extremal-prime product for composite integers. -/
def ExplicitCollapseStatement (n : ℕ) : Prop :=
  ∀ hn : 1 < n,
    (n.minFac = maxPrimeFactor n ↔ IsPrimePow n) ∧
    (PrimeSupport.primeSupportWidth n = 0 ↔ IsPrimePow n) ∧
    (¬n.Prime →
      (n.minFac * maxPrimeFactor n = n ↔ Ω n = 2))

/-- Least-prime peeling is already unconditional in the structural package. -/
theorem LEAST_PRIME_PEEL_GATE_PROOF (n : ℕ) :
    LeastPrimePeelStatement n := by
  intro hn
  exact ⟨Nat.minFac_prime (by omega),
    minFac_mul_maxProperFactor n,
    maxProperFactor_lt hn,
    Stripping.leastPrime_strip_factorization hn,
    Rank.omega_maxProperFactor hn⟩

/-- Greatest-prime peeling is already unconditional in the structural
package. -/
theorem GREATEST_PRIME_PEEL_GATE_PROOF (n : ℕ) :
    GreatestPrimePeelStatement n := by
  intro hn
  exact ⟨maxPrimeFactor_prime hn,
    maxPrimeFactor_mul_leastPrimeCoatom hn,
    leastPrimeCoatom_lt hn,
    Stripping.greatestPrime_strip_factorization hn,
    Rank.omega_leastPrimeCoatom hn⟩

/-- Tropical multiplication laws plus the finite canonical stripping package
close the concrete multiplicative bounded-descent gate. -/
theorem MULTIPLICATIVE_BV_DESCENT_GATE_PROOF (n : ℕ) :
    MultiplicativeBVDescentStatement n := by
  refine ⟨PrimeSupport.TROPICAL_PRIME_SUPPORT_LAWS,
    CoatomLaws.TROPICAL_COATOM_LAWS, ?_⟩
  intro hn
  exact Stripping.CANONICAL_STRIPPING_PACKAGE hn

/-- Mellin, Gibbs, centered-moment, variance, and entropy reflection close the
concrete arithmetic-geometric spectral gate. -/
theorem ARITHMETIC_GEOMETRY_SPECTRAL_GATE_PROOF (n : ℕ) :
    ArithmeticGeometrySpectralStatement n := by
  intro hn
  exact ⟨Mellin.MELLIN_EXTREMA_DUALITY hn,
    Mellin.GIBBS_COMPLEMENT_DUALITY hn,
    Mellin.MOMENT_ENTROPY_DUALITY hn⟩

/-- Prime-power endpoint collapse and rank-two product collapse close the
terminal gate. -/
theorem EXPLICIT_COLLAPSE_GATE_PROOF (n : ℕ) :
    ExplicitCollapseStatement n := by
  intro hn
  exact ⟨PrimeSupport.MINFAC_EQ_MAX_PRIME_FACTOR_IFF_PRIME_POWER hn,
    PrimeSupport.primeSupportWidth_eq_zero_iff_primePower hn,
    fun hcomp =>
      RankTwo.MIN_MAX_PRIME_PRODUCT_EQ_IFF_OMEGA_EQ_TWO hn hcomp⟩

/-- The exact concrete five-gate specification. -/
def concreteSpecification (n : ℕ) : MonsterSpecification n where
  leastPrimePeelStatement := LeastPrimePeelStatement n
  greatestPrimePeelStatement := GreatestPrimePeelStatement n
  multiplicativeBVDescentStatement := MultiplicativeBVDescentStatement n
  arithmeticGeometrySpectralStatement := ArithmeticGeometrySpectralStatement n
  explicitCollapseStatement := ExplicitCollapseStatement n

instance concreteLeastPrimePeelGate (n : ℕ) :
    LeastPrimePeelGate (concreteSpecification n) where
  proof := LEAST_PRIME_PEEL_GATE_PROOF n

instance concreteGreatestPrimePeelGate (n : ℕ) :
    GreatestPrimePeelGate (concreteSpecification n) where
  proof := GREATEST_PRIME_PEEL_GATE_PROOF n

instance concreteMultiplicativeBVDescentGate (n : ℕ) :
    MultiplicativeBVDescentGate (concreteSpecification n) where
  proof := MULTIPLICATIVE_BV_DESCENT_GATE_PROOF n

instance concreteArithmeticGeometrySpectralGate (n : ℕ) :
    ArithmeticGeometrySpectralGate (concreteSpecification n) where
  proof := ARITHMETIC_GEOMETRY_SPECTRAL_GATE_PROOF n

instance concreteExplicitCollapseGate (n : ℕ) :
    ExplicitCollapseGate (concreteSpecification n) where
  proof := EXPLICIT_COLLAPSE_GATE_PROOF n

/-- The complete explicit theorem package produced by the concrete receiver. -/
def ConcreteMonsterPackage (n : ℕ) : Prop :=
  StructuralFactorPackage n ∧
  LeastPrimePeelStatement n ∧
  GreatestPrimePeelStatement n ∧
  MultiplicativeBVDescentStatement n ∧
  ArithmeticGeometrySpectralStatement n ∧
  ExplicitCollapseStatement n

/-- The generic receiver specialized to the exact concrete contract. -/
theorem MONSTER_THEOREM_CONCRETE_RECEIVER {n : ℕ} (hn : 1 < n) :
    MonsterConclusion (concreteSpecification n) :=
  MONSTER_THEOREM_FROM_GATES hn (concreteSpecification n)

/-- Unconditional concrete formal closure of all five factor-extrema Monster
gates for every nontrivial integer. -/
theorem MONSTER_THEOREM {n : ℕ} (hn : 1 < n) :
    ConcreteMonsterPackage n := by
  have h := MONSTER_THEOREM_CONCRETE_RECEIVER hn
  exact ⟨h.structural,
    h.spine.leastPrimePeelProof,
    h.spine.greatestPrimePeelProof,
    h.spine.multiplicativeBVDescentProof,
    h.spine.arithmeticGeometrySpectralProof,
    h.spine.explicitCollapseProof⟩

/-- Compatibility alias for the explicitly concrete name used during the
transition from the generic receiver. -/
theorem MONSTER_THEOREM_CONCRETE {n : ℕ} (hn : 1 < n) :
    ConcreteMonsterPackage n :=
  MONSTER_THEOREM hn

end Monster
end FactorExtrema
