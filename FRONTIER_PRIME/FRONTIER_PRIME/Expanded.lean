-- Branch: main · Target: Discussion
-- FRONTIER_PRIME
-- Fully expanded Lean endpoints E01–E16
-- Sole conjectural input: CX_DedekindGRH
-- Toolchain: Lean 4.33.0
-- Status: Prelean endpoint specification, native verification pending

import FRONTIER_PRIME.main

noncomputable section

namespace FrontierPrime.Expanded

open PrimeSeedAdmissibility
open TheEndOfRH
open NumberField
open NumberField.InfinitePlace
open Filter Asymptotics
open scoped Classical BigOperators Topology

set_option autoImplicit false

/- ============================================================
   CX-01 · DEDEKIND GENERALIZED RIEMANN HYPOTHESIS
   ============================================================ -/

def FieldRH (K : Type) [Field K] [NumberField K] : Prop :=
  Nonempty (DedekindContinuation K) ∧
  ∀ F : DedekindContinuation K,
    ∀ ρ : ℂ,
      InCriticalStrip ρ →
      F.value ρ = 0 →
      ρ.re = (1 : ℝ) / 2

def CX_DedekindGRH : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    FieldRH K

example :
    CX_DedekindGRH =
      TheEndOfRH.ALL_FIELD_DEDEKIND_RH :=
  rfl

/- ============================================================
   E01 · TRIPLE WEIGHTS
   Uniform three-form Selberg sieve construction
   ============================================================ -/

def E01_TripleWeights : Prop :=
  ∃ A : ℝ, 0 < A ∧
  ∃ N : ℕ,
    ∀ X : ℕ, N ≤ X →
    ∀ a b : ℕ,
      (a, b) ∈ multiplierPairs (cap X) →
      ∃ p : Plan X,
        ((trialRange X a b).card : ℝ) *
          sieveForm p.D p.w (residueDensity a b)
          ≤ A * tripleCost X a b ∧
        ∀ d ∈ p.D,
        ∀ e ∈ p.D,
          (p.level : ℝ)^4 *
            |residual
              (trialRange X a b)
              (forms a b)
              ((trialRange X a b).card : ℝ)
              (residueDensity a b)
              d e|
            ≤ A * tripleCost X a b

/- ============================================================
   E02 · UNCONDITIONAL DEPTH SUMMABILITY
   All prime roots and every depth h ≥ 2
   ============================================================ -/

def E02_DepthStatement : Prop :=
  Summable
    (fun z : PrimeRoot × ℕ =>
      Real.log
        (primeChain z.1.val (z.2 + 2) : ℝ) /
        (primeChain z.1.val (z.2 + 2) : ℝ))

/- ============================================================
   E03 · UNCONDITIONAL MERSENNE-HIT SUMMABILITY
   The subseries consisting of genuine Mersenne-prime exponents
   ============================================================ -/

def E03_HitStatement : Prop :=
  Summable
    (fun z :
      {z : PrimeRoot × ℕ //
        Nat.Prime
          (mersenne (primeChain z.1.val (z.2 + 2)))} =>
      Real.log
        (primeChain z.val.1.val (z.val.2 + 2) : ℝ) /
        (primeChain z.val.1.val (z.val.2 + 2) : ℝ))

theorem E03_of_E02
    (h : E02_DepthStatement) :
    E03_HitStatement := by
  have hs :
      Summable
        (fun z : PrimeRoot × ℕ =>
          mass (node z)) := h
  exact hs.subtype
    {z : PrimeRoot × ℕ |
      Nat.Prime (mersenne (node z))}

/- ============================================================
   E04 · SPLIT WEIGHTS
   Uniform one-dimensional Selberg sieve construction
   ============================================================ -/

def E04_SplitWeights : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧
  ∃ N : ℕ,
    ∀ X : ℕ, N ≤ X →
    ∀ m : ℕ, eligible X m →
      ∃ p : Plan X,
        (∀ d ∈ p.D, goodIndex m p.level d) ∧
        splitScale X m *
          sieveForm p.D p.w splitDensity
          ≤ A * splitCost X m

/- ============================================================
   COMMON NUMBER-FIELD DATA
   K(m,n) = ℚ(ζₘ, 2^(1/m), ζₙ)
   ============================================================ -/

def definingPolynomial (m n : ℕ) : Polynomial ℚ :=
  (Polynomial.X ^ m - Polynomial.C 2) *
  (Polynomial.X ^ n - Polynomial.C 1)

abbrev KField (m n : ℕ) :=
  (definingPolynomial m n).SplittingField

local instance (priority := low)
    kFieldNumberField (m n : ℕ) :
    NumberField (KField m n) :=
  NumberField.of_module_finite ℚ
    (definingPolynomial m n).SplittingField

def degreeK (m n : ℕ) : ℕ :=
  Module.finrank ℚ (KField m n)

def logDiscK (m n : ℕ) : ℝ :=
  Real.log |(NumberField.discr (KField m n) : ℝ)|

abbrev rCount (m n : ℕ) :=
  nrRealPlaces (KField m n)

abbrev cCount (m n : ℕ) :=
  nrComplexPlaces (KField m n)

def primesAbove (m n q : ℕ) : ℕ :=
  ((Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver
    (𝓞 (KField m n))).ncard

def inertiaDegree (m n q : ℕ) : ℕ :=
  (Ideal.span {(q : ℤ)} : Ideal ℤ).inertiaDegIn
    (𝓞 (KField m n))

def fullySplit (m n q : ℕ) : Prop :=
  Nat.Prime q ∧
  primesAbove m n q = degreeK m n

def splitTest (m n q : ℕ) : Prop :=
  Nat.Prime q ∧
  (Polynomial.X ^ m - Polynomial.C 2 :
    Polynomial (ZMod q)).Splits ∧
  (Polynomial.X ^ n - Polynomial.C 1 :
    Polynomial (ZMod q)).Splits

/- ============================================================
   E05 · COMPLETE SPLITTING CRITERION
   Equivalence between residue splitting and field splitting
   ============================================================ -/

def E05_SplittingCriterion : Prop :=
  ∀ m n : ℕ,
    2 ≤ m →
    2 ∣ m →
    1 ≤ n →
    Squarefree n →
    Nat.Coprime n m →
    ∀ q : ℕ,
      m < q →
      n < q →
      Nat.Prime q →
      (splitTest m n q ↔ fullySplit m n q)

/- ============================================================
   E06 · DEGREE FACTORIZATION
   Full relative cyclotomic degree
   ============================================================ -/

def E06_DegreeFactorization : Prop :=
  ∀ m n : ℕ,
    2 ≤ m →
    2 ∣ m →
    1 ≤ n →
    Squarefree n →
    Nat.Coprime n m →
    degreeK m n = degreeK m 1 * n.totient

/- ============================================================
   E07 · UNIFORM DISCRIMINANT BOUND
   One absolute constant for the entire field family
   ============================================================ -/

def E07_DiscriminantBound : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ m n : ℕ,
      2 ≤ m →
      2 ∣ m →
      1 ≤ n →
      Squarefree n →
      Nat.Coprime n m →
      logDiscK m n ≤
        A * (degreeK m n : ℝ) *
          Real.log (2 * (m : ℝ) * (n : ℝ))

/- ============================================================
   E08 · DEDEKIND ZETA EULER PRODUCT
   Locally uniform convergence on Re(s) > 1
   ============================================================ -/

def rightHalf : Set ℂ :=
  {z : ℂ | 1 < z.re}

def eulerFactor (m n q : ℕ) (z : ℂ) : ℂ :=
  if q.Prime then
    ((1 - Complex.exp
      (-(inertiaDegree m n q : ℂ) *
        (Real.log q : ℂ) * z)) ^
          primesAbove m n q)⁻¹
  else 1

def E08_EulerProduct (m n : ℕ) : Prop :=
  TendstoLocallyUniformlyOn
    (fun S : Finset ℕ =>
      fun z : ℂ =>
        ∏ q ∈ S, eulerFactor m n q z)
    (NumberField.dedekindZeta (KField m n))
    atTop
    rightHalf

/- ============================================================
   COMMON ANALYTICAL DATA
   Dedekind continuation and zeros with analytic multiplicities
   ============================================================ -/

variable {m n : ℕ}

abbrev ZeroIndex
    (F : DedekindContinuation (KField m n)) :=
  Σ z : {z : ℂ //
    InCriticalStrip z ∧ F.value z = 0},
      Fin (analyticOrderNatAt F.value z.val)

def zeroValue
    (F : DedekindContinuation (KField m n))
    (i : ZeroIndex F) : ℂ :=
  i.1.val

def completed
    (r c : ℕ)
    (δ : ℝ)
    (Z : ℂ → ℂ)
    (z : ℂ) : ℂ :=
  z * (z - 1) *
    Complex.exp
      (z * ((δ : ℂ) / 2 -
        (r : ℂ) / 2 * (Real.log Real.pi : ℂ) -
        (c : ℂ) * (Real.log (2 * Real.pi) : ℂ))) *
    (Complex.Gamma (z / 2)) ^ r *
    (Complex.Gamma z) ^ c *
    Z z

def exponential (A B z : ℂ) : ℂ :=
  Complex.exp (A + z * B)

def genusFactor (ρ z : ℂ) : ℂ :=
  (1 - z / ρ) * Complex.exp (z / ρ)

/- ============================================================
   E09 · SYMMETRIC HADAMARD PRODUCT
   Entire completion, functional equation and genus-one product
   ============================================================ -/

def E09_HadamardProduct
    (F : DedekindContinuation (KField m n)) : Prop :=
  ∃ (Q : ℂ → ℂ) (A B : ℂ),
    (∀ z : ℂ,
      0 < z.re →
      z ≠ 1 →
      Q z =
        completed
          (rCount m n)
          (cCount m n)
          (logDiscK m n)
          F.value z) ∧
    (∀ z : ℂ, Q (1 - z) = Q z) ∧
    TendstoLocallyUniformlyOn
      (fun S : Finset (ZeroIndex F) =>
        fun z : ℂ =>
          exponential A B z *
            ∏ i ∈ S,
              genusFactor (zeroValue F i) z)
      Q
      atTop
      Set.univ

/- ============================================================
   E10 · POSITIVE EVEN-AXIS IDENTITY
   Exact Poisson sum at every positive even integer
   ============================================================ -/

def poisson (j : ℕ) (z : ℂ) : ℝ :=
  (2 * (j : ℝ) - z.re) /
    ((2 * (j : ℝ) - z.re)^2 + z.im^2)

def eulerTerm (m n j q : ℕ) : ℝ :=
  if q.Prime then
    (primesAbove m n q : ℝ) *
    (inertiaDegree m n q : ℝ) *
    Real.log (q : ℝ) /
      ((q : ℝ) ^ (2 * j * inertiaDegree m n q) - 1)
  else 0

def axis (r c j : ℕ) (δ : ℝ) : ℝ :=
  1 / (2 * (j : ℝ)) +
  1 / (2 * (j : ℝ) - 1) +
  δ / 2 +
  (r : ℝ) / 2 *
    ((harmonic (j - 1) : ℝ) -
      Real.eulerMascheroniConstant -
      Real.log Real.pi) +
  (c : ℝ) *
    ((harmonic (2 * j - 1) : ℝ) -
      Real.eulerMascheroniConstant -
      Real.log (2 * Real.pi))

def E10_AxisIdentity
    (F : DedekindContinuation (KField m n)) : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    ∃ E : ℝ,
      HasSum (eulerTerm m n j) E ∧
      HasSum
        (fun i : ZeroIndex F =>
          poisson j (zeroValue F i))
        (axis
          (rCount m n)
          (cCount m n)
          j
          (logDiscK m n) - E)

/- ============================================================
   E11 · UNIT-INTERVAL EXPLICIT IDENTITY
   Integrated zero kernel and prime-power function
   ============================================================ -/

def kernel (v : ℕ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1,
    (((((v : ℝ) + t : ℝ) : ℂ) ^ z -
      (((1 : ℝ) + t : ℝ) : ℂ) ^ z) / z)

def logStep (x : ℝ) : ℝ :=
  (x + 1) * Real.log (x + 1) -
    x * Real.log x

def arch (r c v : ℕ) : ℝ :=
  -(logStep (v : ℝ) - logStep 1) +
  ((r : ℝ) / 2 + (c : ℝ)) *
    (logStep ((v : ℝ) - 1) - logStep 0) +
  (r : ℝ) / 2 *
    (logStep ((v : ℝ) + 1) - logStep 2)

def localMass (m n v q : ℕ) : ℝ :=
  (primesAbove m n q : ℝ) *
    ((inertiaDegree m n q *
      (Nat.log q v / inertiaDegree m n q) : ℕ) : ℝ) *
    Real.log (q : ℝ)

def psi (m n v : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 2 v).filter Nat.Prime,
    localMass m n v q

def E11_UnitIdentity
    (F : DedekindContinuation (KField m n)) : Prop :=
  ∀ v : ℕ, 2 ≤ v →
    HasSum
      (fun i : ZeroIndex F =>
        (kernel v (zeroValue F i)).re)
      ((v : ℝ) - 1 -
        arch (rCount m n) (cCount m n) v -
        psi m n v)

/- ============================================================
   E12 · UNIFORM DEDEKIND PRIME-POWER ESTIMATE
   Preferred analytical construction endpoint
   ============================================================ -/

def errorSize (m n v : ℕ) : ℝ :=
  Real.sqrt (v : ℝ) *
  Real.log (2 * (v : ℝ)) *
    (logDiscK m n +
      (degreeK m n : ℝ) *
        Real.log (2 * (v : ℝ)))

def E12_UniformPsi : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ m n : ℕ,
      2 ≤ m →
      2 ∣ m →
      1 ≤ n →
      Squarefree n →
      Nat.Coprime n m →
      FieldRH (KField m n) →
      ∀ v : ℕ, 2 ≤ v →
        |psi m n v - (v : ℝ)| ≤
          A * errorSize m n v

def E12_PrimePowerGoal : Prop :=
  CX_DedekindGRH →
    ∃ A : ℝ, 0 < A ∧
      ∀ m n : ℕ,
        2 ≤ m →
        2 ∣ m →
        1 ≤ n →
        Squarefree n →
        Nat.Coprime n m →
        ∀ v : ℕ, 2 ≤ v →
          |psi m n v - (v : ℝ)| ≤
            A * errorSize m n v

/- ============================================================
   E13 · UNIFORM EFFECTIVE CHEBOTAREV
   Completely split rational primes
   ============================================================ -/

def windowCount
    (P : ℕ → ℕ → ℕ → Prop)
    (m n u v : ℕ) : ℝ :=
  (((Finset.Ioc u v).filter (P m n)).card : ℝ)

def liPart (u v : ℕ) : ℝ :=
  ∫ t in (u : ℝ)..(v : ℝ),
    (Real.log t)⁻¹

def E13_UniformChebotarev : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ m n : ℕ,
      2 ≤ m →
      2 ∣ m →
      1 ≤ n →
      Squarefree n →
      Nat.Coprime n m →
      FieldRH (KField m n) →
      ∀ v : ℕ, 2 ≤ v →
        |windowCount fullySplit m n 1 v -
          liPart 2 v / (degreeK m n : ℝ)|
          ≤ C * errorSize m n v

/- ============================================================
   E14 · UNIFORM SPLIT-PRIME DISTRIBUTION
   Centered progression estimates for the Selberg sieve
   ============================================================ -/

def E14_UniformSplitCount : Prop :=
  ∃ B : ℝ, 0 < B ∧
  ∃ N : ℕ,
    ∀ X : ℕ, N ≤ X →
    ∀ m : ℕ, eligible X m →
      ∃ Y : ℝ,
        Y ≤ B * splitScale X m ∧
        ∀ J : ℕ,
          1 ≤ J →
          J^20 ≤ X →
          ∀ d e : ℕ,
            goodIndex m J d →
            goodIndex m J e →
            (J : ℝ)^4 *
              |progressionCount X m (Nat.lcm d e) -
                Y * splitDensity d e|
              ≤ B * (unitCost 2 X / (m : ℝ))

def E14_DistributionGoal : Prop :=
  CX_DedekindGRH → E14_UniformSplitCount

/- ============================================================
   E15 · EXCEPTIONAL-ROOT RECIPROCAL TAIL
   Strict real cutoff and explicit summability
   ============================================================ -/

def exceptionalRoot (r : ℕ) : Prop :=
  IsPrimeRoot r ∧
  ∃ h : ℕ,
    1 ≤ h ∧
    (primeChain r h : ℝ) ≤
      (r : ℝ) * Real.sqrt (Real.log r) ∧
    Nat.Prime (mersenne (primeChain r h))

def reciprocalMass (r : ℕ) : ℝ :=
  if exceptionalRoot r then
    1 / (r : ℝ)
  else 0

def exceptionalTail (x : ℝ) : ℝ :=
  ∑' r : ℕ,
    if x < (r : ℝ) ∧ exceptionalRoot r then
      1 / (r : ℝ)
    else 0

def E15_RealTailStatement : Prop :=
  Summable reciprocalMass ∧
  exceptionalTail =O[atTop]
    (fun x : ℝ =>
      Real.log (Real.log x) / Real.log x)

/- ============================================================
   E16 · FINAL FRONTIER_PRIME STATEMENT
   Unconditional depth and conditional exceptional-root tail
   ============================================================ -/

def E16_RequestedStatements : Prop :=
  E02_DepthStatement ∧
    (CX_DedekindGRH → E15_RealTailStatement)

/- ============================================================
   EXACT COMPATIBILITY WITH THE ORIGINAL PROJECT TARGETS
   ============================================================ -/

example : E01_TripleWeights = FrontierPrime.TripleWeights :=
  rfl

example : E02_DepthStatement = FrontierPrime.DepthStatement :=
  rfl

example : E04_SplitWeights = FrontierPrime.SplitWeights :=
  rfl

example :
    E14_UniformSplitCount = FrontierPrime.UniformSplitCount :=
  rfl

example :
    E15_RealTailStatement = FrontierPrime.RealTailStatement :=
  rfl

example :
    E16_RequestedStatements = FrontierPrime.RequestedStatements :=
  rfl

/- ============================================================
   REDUCED CONSTRUCTION LIST
   E01 + E04 + (CX → E14) suffice for E16
   ============================================================ -/

theorem E02_of_E01
    (h01 : E01_TripleWeights) :
    E02_DepthStatement :=
  FrontierPrime.FRONTIER_PRIME_DEPTH h01

theorem E03_of_E01
    (h01 : E01_TripleWeights) :
    E03_HitStatement :=
  E03_of_E02 (E02_of_E01 h01)

theorem E15_of_E04_E14
    (h04 : E04_SplitWeights)
    (h14 : E14_UniformSplitCount) :
    E15_RealTailStatement :=
  FrontierPrime.real_tail_of_nat
    (FrontierPrime.exceptional_of_progressions h04
      (FrontierPrime.progressions_of_uniform h14))

theorem E16_of_E01_E04_E14
    (h01 : E01_TripleWeights)
    (h04 : E04_SplitWeights)
    (h14 : CX_DedekindGRH → E14_UniformSplitCount) :
    E16_RequestedStatements :=
  ⟨E02_of_E01 h01,
    fun hGRH => E15_of_E04_E14 h04 (h14 hGRH)⟩

/- ============================================================
   FINAL CONSTRUCTION OBLIGATION

   Prove the following proposition without additional CX.
   ============================================================ -/

def FRONTIER_PRIME_CONSTRUCTION : Prop :=
  E01_TripleWeights ∧
  E04_SplitWeights ∧
  (CX_DedekindGRH → E14_UniformSplitCount)

theorem FRONTIER_PRIME_FINAL_OF_CONSTRUCTION
    (h : FRONTIER_PRIME_CONSTRUCTION) :
    E02_DepthStatement ∧
    E03_HitStatement ∧
    (CX_DedekindGRH → E15_RealTailStatement) := by
  obtain ⟨h01, h04, h14⟩ := h
  exact ⟨E02_of_E01 h01,
         E03_of_E01 h01,
         fun hx => E15_of_E04_E14 h04 (h14 hx)⟩

/- ============================================================
   INTENDED FINAL THEOREM SIGNATURE

   theorem FRONTIER_PRIME_FINAL :
       E02_DepthStatement ∧
       E03_HitStatement ∧
       (CX_DedekindGRH → E15_RealTailStatement)

   No further conjectural inputs.
   ============================================================ -/

end FrontierPrime.Expanded

end