import OddZetaConditional.OddZetaUniformStructuralClosure
import OddZetaConditional.ConjectureZetaOddConsequences
import OddZetaConditional.UniformAdjacentQQRHObstruction
import LanglandsAssembly.GrandRHPrimeTail

/-!
# A noncircular RH-to-odd-zeta finite-arithmetic reduction

This module removes the registered QQRH inhabitant and the broad
`QQRHPrimitiveContentBridge` from the forward RH route.

First, literal Mathlib RH directly implies native all-slope QQRH and all
canonical zero-cone inequalities.  This is genuine zero geometry, but it does
not force the positive canonical arithmetic costs to approach zero.

Second, a literal one-datum Riemann-zeta `AutomorphicData` is defined.  Under
four explicit analytic providers, RH yields subexponential growth of its
actual finite prime-Laguerre sequence.  One separately named finite arithmetic
extraction law then turns any such subexponential estimate into the canonical
integer cross-checks.  The resulting theorem has the desired conclusion

  RH -> CONJECTURE_ZETA_ODD -> all odd zeta values irrational,

where the first arrow still depends on the explicit extraction package.
No QQRH endpoint axiom, direct CZO axiom, or irrationality assumption occurs.

The extraction package is the remaining novel arithmetic theorem; this file
provides the exact receiver but does not assert an inhabitant.

PREPARED_SOURCE: static source preparation only.  No assistant-local Lean,
Lake, kernel audit, hashing, or native execution has been performed.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.RHToOddZetaFiniteArithmetic

open UniformAdjacentSaturation
open UniformAdjacentQQRHAttachment
open UniformAdjacentQQRHObstruction
open LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton
open LanglandsAssembly.GrandRHPrimeTail

private theorem openStrip_not_trivial_zero
    (s : ℂ) (hs : 0 < s.re) :
    ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
  rintro ⟨n, hn⟩
  have hre := congrArg Complex.re hn
  norm_num at hre
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

private theorem openStrip_ne_one
    (s : ℂ) (hs : s.re < 1) : s ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  norm_num at hre
  linarith

/-- Mathlib RH itself excludes every positive-slope open QQRH wedge.
No registered QQRH endpoint inhabitant is used. -/
theorem ALL_SLOPE_QQRH_OF_RH
    (hRH : _root_.RiemannHypothesis) : AllSlopeQQRH := by
  intro m _hm s hs0 hs1 hw hz
  have hre : s.re = (1 : ℝ) / 2 :=
    hRH s hz (openStrip_not_trivial_zero s hs0)
      (openStrip_ne_one s hs1)
  have hneg : |s.im| < 0 := by
    simpa [hre] using hw
  exact (not_lt_of_ge (abs_nonneg s.im)) hneg

/-- RH closes all canonical zero cones.  This deliberately stops before
arithmetic admission: the cone is automatic when the horizontal zero
displacement vanishes, independently of the size of the positive cost. -/
theorem ALL_CANONICAL_ZERO_INTEGER_CONES_OF_RH
    (hRH : _root_.RiemannHypothesis) :
    ∀ k : ℕ, 1 ≤ k → ∀ J n : ℕ,
      NativeZeroIntegerCone (OddZetaEulerHankel.hankelRoot k) J n := by
  have hq : AllSlopeQQRH := ALL_SLOPE_QQRH_OF_RH hRH
  intro k hk J n
  have hcost :
      0 < cost (OddZetaEulerHankel.hankelRoot k) J n :=
    ConjectureZetaOdd.StructuralProviders.cost_pos
      OddZetaUniformStructuralClosure.canonicalStructuralProviders
      k hk J n
  exact
    (NATIVE_QQRH_ARITHMETIC_SLOPE_IFF_ZERO_INTEGER_CONE
      (OddZetaEulerHankel.hankelRoot k) J n hcost).mp
      (hq
        (arithmeticSlope (OddZetaEulerHankel.hankelRoot k) J n)
        (arithmeticSlope_pos
          (OddZetaEulerHankel.hankelRoot k) J n hcost))

/-- Literal one-datum arithmetic model for the Riemann zeta function.
Only `standardL`, `vonMangoldt`, and `poleFactor` enter the finite
prime-Laguerre branch used below; the two coefficient fields are set to zero
rather than silently identified with a different automorphic family. -/
def riemannArithmeticData : AutomorphicData where
  Datum := PUnit
  dual := id
  standardL := fun _ => riemannZeta
  coefficients := fun _ _ => 0
  inverseCoefficients := fun _ _ => 0
  vonMangoldt := fun _ n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
  poleFactor := fun _ s => s - 1
  hardyOrder := fun _ => 0

abbrev riemannDatum : riemannArithmeticData.Datum := PUnit.unit

/-- RH gives the literal right-zero-free condition for the one-datum model. -/
theorem RIEMANN_RIGHT_ZERO_FREE_OF_RH
    (hRH : _root_.RiemannHypothesis) :
    RightZeroFreeAt riemannArithmeticData riemannDatum := by
  intro rho hzero hright
  have hz : riemannZeta rho = 0 := by
    simpa [riemannArithmeticData, riemannDatum] using hzero.2.2
  have hre : rho.re = (1 : ℝ) / 2 :=
    hRH rho hz (openStrip_not_trivial_zero rho hzero.1)
      (openStrip_ne_one rho hzero.2.1)
  linarith

/-- Explicit analytic inputs for the literal Riemann prime-Laguerre sequence.
They are standard analytic/formula obligations, not target RH or odd-zeta
irrationality statements. -/
structure RiemannPrimeLaguerreProviders : Prop where
  primeLaguerreIdentity : PrimeLaguerreIdentity riemannArithmeticData
  absolutePrimeMoment : AbsolutePrimeMomentSummability riemannArithmeticData
  laguerreTailEnvelope : LaguerreTailEnvelope riemannArithmeticData
  zeroFreeTaylorControl : NoRightZeroTaylorControl riemannArithmeticData

/-- The project tail receiver packages the first three literal providers into
its precise exponential truncation interface. -/
theorem RIEMANN_EXPONENTIAL_TAIL
    (P : RiemannPrimeLaguerreProviders) :
    ExponentialTail riemannArithmeticData :=
  exponentialTail_of_primeMoment riemannArithmeticData
    P.primeLaguerreIdentity P.absolutePrimeMoment P.laguerreTailEnvelope

/-- Noncircular analytic half: RH implies subexponential growth of the literal
finite Riemann prime-Laguerre sequence, once the stated formula/tail/control
providers are supplied. -/
theorem RIEMANN_FINITE_PRIME_LAGUERRE_BOUND_OF_RH
    (P : RiemannPrimeLaguerreProviders)
    (hRH : _root_.RiemannHypothesis) :
    FiniteArithmeticBound riemannArithmeticData := by
  intro D
  have hright : RightZeroFreeAt riemannArithmeticData D := by
    cases D
    exact RIEMANN_RIGHT_ZERO_FREE_OF_RH hRH
  have htaylor : Subexponential (taylorCoefficient riemannArithmeticData D) :=
    P.zeroFreeTaylorControl D hright
  exact
    (subexponential_iff_of_boundedDifference
      (boundedDifference_of_exponentialTail riemannArithmeticData
        (RIEMANN_EXPONENTIAL_TAIL P) D)).1 htaylor

/-- The exact remaining arithmetic extraction theorem.
For each odd weight it selects one real exponential base.  Any certified
subexponential bound at that base must yield, for every denominator budget,
an actual canonical cross-numerator certificate. -/
structure RiemannPrimeLaguerreCanonicalExtraction where
  base : ℕ → ℝ
  base_gt_one : ∀ k : ℕ, 1 ≤ k → 1 < base k
  extract :
    ∀ k : ℕ, 1 ≤ k →
    ∀ B : ℕ, 1 ≤ B →
    ∀ C : ℝ, 0 ≤ C →
      (∀ m : ℕ,
        ‖finitePrimeLaguerre riemannArithmeticData riemannDatum m‖ ≤
          C * (base k) ^ m) →
      ∃ J n : ℕ,
        CrossCheck (OddZetaEulerHankel.hankelRoot k) B J n

/-- Named remaining conjecture.  It is strictly more concrete than the former
QQRH-to-content implication: its input is the defined finite prime-Laguerre
sequence and its output is the decidable integer inequality `B*Delta < q0`. -/
def CONJECTURE_RH_ODD_ZETA_EXTRACTION : Prop :=
  Nonempty RiemannPrimeLaguerreCanonicalExtraction

/-- Literal finite prime-Laguerre control plus the extraction package gives
the fixed canonical conjecture. -/
theorem RIEMANN_FINITE_PRIME_LAGUERRE_TO_CONJECTURE_ZETA_ODD
    (E : RiemannPrimeLaguerreCanonicalExtraction)
    (hFinite : FiniteArithmeticBound riemannArithmeticData) :
    CONJECTURE_ZETA_ODD := by
  apply
    ConjectureZetaOddConsequences.CONJECTURE_ZETA_ODD_IFF_UNIFORM_CROSS_ADMISSION.mpr
  intro k hk B hB
  obtain ⟨C, hC, hbound⟩ :=
    hFinite riemannDatum (E.base k) (E.base_gt_one k hk)
  exact E.extract k hk B hB C hC hbound

/-- Main reduction: the broad QQRH primitive-content axiom is replaced by
one literal finite-arithmetic extraction package. -/
theorem RH_TO_CONJECTURE_ZETA_ODD_OF_PRIME_LAGUERRE_EXTRACTION
    (P : RiemannPrimeLaguerreProviders)
    (E : RiemannPrimeLaguerreCanonicalExtraction)
    (hRH : _root_.RiemannHypothesis) :
    CONJECTURE_ZETA_ODD :=
  RIEMANN_FINITE_PRIME_LAGUERRE_TO_CONJECTURE_ZETA_ODD E
    (RIEMANN_FINITE_PRIME_LAGUERRE_BOUND_OF_RH P hRH)

/-- The intended actual conclusion.  The only new nonanalytic research input
is the finite prime-Laguerre-to-canonical extraction package. -/
theorem RH_TO_ALL_ODD_ZETA_IRRATIONAL_OF_PRIME_LAGUERRE_EXTRACTION
    (P : RiemannPrimeLaguerreProviders)
    (E : RiemannPrimeLaguerreCanonicalExtraction)
    (hRH : _root_.RiemannHypothesis) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  CONJECTURE_ZETA_ODD_IMPLIES_ALL_ODD_ZETA_IRRATIONAL
    (RH_TO_CONJECTURE_ZETA_ODD_OF_PRIME_LAGUERRE_EXTRACTION P E hRH)

/-- Same closure with the named extraction conjecture exposed as a single
ordinary hypothesis. -/
theorem RH_TO_ALL_ODD_ZETA_IRRATIONAL_OF_EXTRACTION_CONJECTURE
    (P : RiemannPrimeLaguerreProviders)
    (hE : CONJECTURE_RH_ODD_ZETA_EXTRACTION)
    (hRH : _root_.RiemannHypothesis) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  RH_TO_ALL_ODD_ZETA_IRRATIONAL_OF_PRIME_LAGUERRE_EXTRACTION
    P (Classical.choice hE) hRH

end AttackOnZeta.RHToOddZetaFiniteArithmetic
