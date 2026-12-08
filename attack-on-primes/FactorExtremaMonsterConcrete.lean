import FactorExtremaMonsterSemantics

/-!
# Concrete factor-extrema Monster theorem

This module gives the five abstract gates in `FactorExtremaMonsterSpine` one
exact arithmetic meaning and discharges all five from the existing
factor-extrema theory.

The concrete contract is:

1. least-prime peeling removes `Nat.minFac n`, lowers `Ω` by one, subtracts its
   factorization coordinate, and extends to the complete least-prime-first
   residual-divisor path;
2. greatest-prime peeling removes `maxPrimeFactor n` with the dual identities
   and complete greatest-prime-first path;
3. multiplicative bounded variation means the two explicit ordered peeling
   paths, every residual dividing `n`, exactly `Ω n` multiplicative steps, an
   exact equation at every step, and terminal residual `1`, together with the
   tropical atom/coatom product laws;
4. the arithmetic-geometric spectral gate is the concrete Mellin/Gibbs/
   moment-entropy bridge;
5. explicit collapse is read from the coordinate map
   `(minFac n, maxPrimeFactor n, Ω n)`.

No theorem-equivalent assumption, free assembly map, selected integer, or
computational-compression premise is introduced. The bounded-variation claim
is discrete and exact: the variation is the number of multiplicative peel
steps, proved equal to `Ω n` in both directions.

The public declaration `FactorExtrema.Monster.MONSTER_THEOREM` is proved
through the direct theorem route, without typeclass inference. The generic
receiver remains available as `MONSTER_THEOREM_FROM_GATES`, and its concrete
specialization is retained as a separately checked compatibility route.

Prepared source is not a native work pass or final certification.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster

/-- Exact least-prime peeling contract, including the complete divisor-valued
least-prime-first descent path. -/
def LeastPrimePeelStatement (n : ℕ) : Prop :=
  ∀ hn : 1 < n,
    n.minFac.Prime ∧
    n.minFac * maxProperFactor n = n ∧
    maxProperFactor n < n ∧
    (maxProperFactor n).factorization =
      n.factorization - Finsupp.single n.minFac 1 ∧
    Ω (maxProperFactor n) = Ω n - 1 ∧
    ∃ path : PeelPath n,
      path.factors = Stripping.ascendingFactors n

/-- Exact greatest-prime peeling contract, including the complete
greatest-prime-first descent path. -/
def GreatestPrimePeelStatement (n : ℕ) : Prop :=
  ∀ hn : 1 < n,
    (maxPrimeFactor n).Prime ∧
    maxPrimeFactor n * leastPrimeCoatom n = n ∧
    leastPrimeCoatom n < n ∧
    (leastPrimeCoatom n).factorization =
      n.factorization - Finsupp.single (maxPrimeFactor n) 1 ∧
    Ω (leastPrimeCoatom n) = Ω n - 1 ∧
    ∃ path : PeelPath n,
      path.factors = Stripping.descendingFactors n

/-- Concrete discrete multiplicative bounded-variation contract.

The witness carries both complete residual-divisor paths, their order, their
common prime-factor multiset, exact transition equations, terminal residuals,
and the exact variation identity `variation = Ω n`. -/
def MultiplicativeBVDescentStatement (n : ℕ) : Prop :=
  PrimeSupport.TropicalPrimeSupportLaws ∧
  CoatomLaws.TropicalCoatomLaws ∧
  (∀ hn : 1 < n, Nonempty (MultiplicativeBVDescentWitness n))

/-- Concrete arithmetic-geometric spectral contract. -/
def ArithmeticGeometrySpectralStatement (n : ℕ) : Prop :=
  ∀ hn : 0 < n, ArithmeticGeometrySpectralBridge n

/-- Concrete terminal collapse contract through the explicit coordinate map.

The first two equivalences identify one-point prime support algebraically and
geometrically. The final implication identifies the rank-two collapse of the
extremal-prime product for composite integers. -/
def ExplicitCollapseStatement (n : ℕ) : Prop :=
  ∀ hn : 1 < n,
    let coordinates := collapseCoordinates n
    (coordinates.leastPrime = coordinates.greatestPrime ↔ IsPrimePow n) ∧
    (PrimeSupport.primeSupportWidth n = 0 ↔ IsPrimePow n) ∧
    (¬n.Prime →
      (coordinates.leastPrime * coordinates.greatestPrime = n ↔
        coordinates.rank = 2))

/-- Least-prime peeling and its complete residual path are unconditional. -/
theorem LEAST_PRIME_PEEL_GATE_PROOF (n : ℕ) :
    LeastPrimePeelStatement n := by
  intro hn
  refine ⟨Nat.minFac_prime (by omega),
    minFac_mul_maxProperFactor n,
    maxProperFactor_lt hn,
    Stripping.leastPrime_strip_factorization hn,
    Rank.omega_maxProperFactor hn, ?_⟩
  exact ⟨leastPeelPath hn, rfl⟩

/-- Greatest-prime peeling and its complete residual path are unconditional. -/
theorem GREATEST_PRIME_PEEL_GATE_PROOF (n : ℕ) :
    GreatestPrimePeelStatement n := by
  intro hn
  refine ⟨maxPrimeFactor_prime hn,
    maxPrimeFactor_mul_leastPrimeCoatom hn,
    leastPrimeCoatom_lt hn,
    Stripping.greatestPrime_strip_factorization hn,
    Rank.omega_leastPrimeCoatom hn, ?_⟩
  exact ⟨greatestPeelPath hn, rfl⟩

/-- Tropical multiplication laws plus the two exact finite-variation peeling
paths close the concrete multiplicative bounded-descent gate. -/
theorem MULTIPLICATIVE_BV_DESCENT_GATE_PROOF (n : ℕ) :
    MultiplicativeBVDescentStatement n := by
  refine ⟨PrimeSupport.TROPICAL_PRIME_SUPPORT_LAWS,
    CoatomLaws.TROPICAL_COATOM_LAWS, ?_⟩
  intro hn
  exact ⟨multiplicativeBVDescentWitness hn⟩

/-- Mellin, Gibbs, centered-moment, variance, and entropy reflection close the
concrete arithmetic-geometric spectral gate. -/
theorem ARITHMETIC_GEOMETRY_SPECTRAL_GATE_PROOF (n : ℕ) :
    ArithmeticGeometrySpectralStatement n := by
  intro hn
  exact {
    mellin := Mellin.MELLIN_EXTREMA_DUALITY hn
    gibbs := Mellin.GIBBS_COMPLEMENT_DUALITY hn
    momentEntropy := Mellin.MOMENT_ENTROPY_DUALITY hn
  }

/-- Prime-power endpoint collapse and rank-two product collapse close the
terminal coordinate readout. -/
theorem EXPLICIT_COLLAPSE_GATE_PROOF (n : ℕ) :
    ExplicitCollapseStatement n := by
  intro hn
  change (n.minFac = maxPrimeFactor n ↔ IsPrimePow n) ∧
    (PrimeSupport.primeSupportWidth n = 0 ↔ IsPrimePow n) ∧
    (¬n.Prime →
      (n.minFac * maxPrimeFactor n = n ↔ Ω n = 2))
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

/-- Backward-compatible conjunction form of the complete theorem package. -/
def ConcreteMonsterPackage (n : ℕ) : Prop :=
  StructuralFactorPackage n ∧
  LeastPrimePeelStatement n ∧
  GreatestPrimePeelStatement n ∧
  MultiplicativeBVDescentStatement n ∧
  ArithmeticGeometrySpectralStatement n ∧
  ExplicitCollapseStatement n

/-- Named-field form of the complete concrete theorem package. -/
structure ConcreteMonsterCertificate (n : ℕ) : Prop where
  structural : StructuralFactorPackage n
  leastPrimePeel : LeastPrimePeelStatement n
  greatestPrimePeel : GreatestPrimePeelStatement n
  multiplicativeBVDescent : MultiplicativeBVDescentStatement n
  arithmeticGeometrySpectral : ArithmeticGeometrySpectralStatement n
  explicitCollapse : ExplicitCollapseStatement n

/-- The generic receiver specialized to the exact concrete contract. -/
theorem MONSTER_THEOREM_CONCRETE_RECEIVER {n : ℕ} (hn : 1 < n) :
    MonsterConclusion (concreteSpecification n) :=
  MONSTER_THEOREM_FROM_GATES hn (concreteSpecification n)

/-- Flatten the concrete receiver. This is retained to audit agreement between
the reusable receiver route and the direct public route. -/
theorem MONSTER_THEOREM_FROM_CONCRETE_RECEIVER {n : ℕ} (hn : 1 < n) :
    ConcreteMonsterPackage n := by
  have h := MONSTER_THEOREM_CONCRETE_RECEIVER hn
  exact ⟨h.structural,
    h.spine.leastPrimePeelProof,
    h.spine.greatestPrimePeelProof,
    h.spine.multiplicativeBVDescentProof,
    h.spine.arithmeticGeometrySpectralProof,
    h.spine.explicitCollapseProof⟩

/-- Direct unconditional concrete closure. No typeclass inference or arbitrary
specification appears in this theorem's proof route. -/
theorem MONSTER_THEOREM_DIRECT {n : ℕ} (hn : 1 < n) :
    ConcreteMonsterPackage n :=
  ⟨STRUCTURAL_FACTOR_EXTREMA hn,
    LEAST_PRIME_PEEL_GATE_PROOF n,
    GREATEST_PRIME_PEEL_GATE_PROOF n,
    MULTIPLICATIVE_BV_DESCENT_GATE_PROOF n,
    ARITHMETIC_GEOMETRY_SPECTRAL_GATE_PROOF n,
    EXPLICIT_COLLAPSE_GATE_PROOF n⟩

/-- Named-field direct certificate. -/
theorem MONSTER_THEOREM_CERTIFICATE {n : ℕ} (hn : 1 < n) :
    ConcreteMonsterCertificate n where
  structural := STRUCTURAL_FACTOR_EXTREMA hn
  leastPrimePeel := LEAST_PRIME_PEEL_GATE_PROOF n
  greatestPrimePeel := GREATEST_PRIME_PEEL_GATE_PROOF n
  multiplicativeBVDescent := MULTIPLICATIVE_BV_DESCENT_GATE_PROOF n
  arithmeticGeometrySpectral := ARITHMETIC_GEOMETRY_SPECTRAL_GATE_PROOF n
  explicitCollapse := EXPLICIT_COLLAPSE_GATE_PROOF n

/-- Public unconditional concrete formal closure of all five factor-extrema
Monster gates for every nontrivial integer. -/
theorem MONSTER_THEOREM {n : ℕ} (hn : 1 < n) :
    ConcreteMonsterPackage n :=
  MONSTER_THEOREM_DIRECT hn

/-- Compatibility alias for the explicitly concrete name used during the
transition from the generic receiver. -/
theorem MONSTER_THEOREM_CONCRETE {n : ℕ} (hn : 1 < n) :
    ConcreteMonsterPackage n :=
  MONSTER_THEOREM hn

end Monster
end FactorExtrema
