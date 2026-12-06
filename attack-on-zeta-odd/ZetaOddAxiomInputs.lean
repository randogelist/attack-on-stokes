import ZetaOddConditional
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Odd-zeta A-Tierable input registry

Source register: A-Tierable-Axioms.txt.
This module copies the historical Langlands native endpoint types, not new
unrestricted axiom constants. The full AHVR original declaration and AHVRPNT
source theorem signatures are preserved in the text register. The active
arithmetic receiver consumes their concrete characterwise output and keeps
the new mixed-phase estimate separate. Historical inputs require exact
identification before they can supply the actual odd-zeta data.

Prepared source only; this extension has not been compiled or audited.
-/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped Topology CompactlySupported BigOperators

namespace ZetaOdd.HistoricalNative

/- Copied from langlands-assembly/LanglandsAssembly/NativeEndpoints.lean
   at 406de8332b5c93bb1767620730c8809d29d37040.
   Namespace and imports adapted; declaration bodies unchanged. -/

/-- The compactly supported real test-function class used by the reconstruction contracts. -/
abbrev TestFunction := C_c(ℝ, ℝ)

/-- The angular cutoff associated with a positive QQRH slope. -/
def slopeCutoff (m : ℝ) : ℝ :=
  (1 - m ^ 2) / (1 + m ^ 2)

/-- Zero exclusion in the critical-strip wedge of slope `m`. -/
def QQRH (m : ℝ) : Prop :=
  ∀ s : ℂ,
    0 < s.re →
    s.re < 1 →
    |s.im| < m * |s.re - (1 : ℝ) / 2| →
    riemannZeta s ≠ 0

/-- QQRH at every positive slope. -/
def AllSlopeQQRH : Prop :=
  ∀ m : ℝ, 0 < m → QQRH m

/-- QQRH on a cofinal collection of positive slopes. -/
def CofinalSlopeQQRH : Prop :=
  ∀ M : ℝ, 0 < M → ∃ m : ℝ, M ≤ m ∧ QQRH m

/-- The slope-indexed angular positivity endpoint, abstracted over the actual profile. -/
def AllSlopePositivity (profile : ℝ → ℝ → ℝ) : Prop :=
  ∀ m : ℝ, 0 < m →
  ∀ r : ℝ, 0 < r →
  ∀ x : ℝ, slopeCutoff m < x → x < 1 →
    0 ≤ deriv (profile r) x

/-- Contract matching the compiled RH/QQRH identification package. -/
structure QQRHIdentification where
  angularProfile : ℝ → ℝ → ℝ
  allSlope : AllSlopeQQRH
  cofinalSlope : CofinalSlopeQQRH
  allSlopePositivity : AllSlopePositivity angularProfile
  rh_iff_allSlope : _root_.RiemannHypothesis ↔ AllSlopeQQRH
  rh_iff_cofinalSlope : _root_.RiemannHypothesis ↔ CofinalSlopeQQRH
  rh_iff_allSlopePositivity :
    _root_.RiemannHypothesis ↔ AllSlopePositivity angularProfile

/-- Contract matching the compiled HVR Bernstein-growth endpoint. -/
structure HVRBernsteinGrowth where
  actualVariation : ℕ → ℝ
  rootScale : ℕ → ℝ
  spectralRadius : ℝ
  rootScale_tendsto : Tendsto rootScale atTop (𝓝 spectralRadius)
  variation_one : ∀ N : ℕ, actualVariation N = 1

/-- Contract matching the compiled positive Hausdorff-measure resolvent endpoint. -/
structure HVRPositiveResolvent where
  sigma : Measure ℝ
  probability : IsProbabilityMeasure sigma
  support_on_unit_interval : sigma (Set.Icc (0 : ℝ) 1) = 1
  actualNormalizedMoment : ℕ → ℝ
  actualKappa : ℝ
  actualKappa_pos : 0 < actualKappa
  actualLogDerivative : ℂ → ℂ
  resolvent : ℂ → ℂ
  moments :
    ∀ n : ℕ, (∫ q : ℝ, q ^ n ∂sigma) = actualNormalizedMoment n
  germ : actualLogDerivative =ᶠ[𝓝 (0 : ℂ)] resolvent
  upperHalfPlane :
    ∀ z : ℂ, 0 < z.im → actualLogDerivative z = resolvent z

/-- Contract matching the principal AHVR self-adjoint/operator realization. -/
structure PrincipalAHVR where
  Hilbert : Type
  Operator : Type
  operator : Operator
  vector : Hilbert
  selfAdjointPredicate : Operator → Prop
  selfAdjoint : selfAdjointPredicate operator
  spectralMeasure : Measure ℝ
  zeroMeasure : Measure ℝ
  exactSpectralMeasure : spectralMeasure = zeroMeasure
  referenceTrace : ℕ → ℝ
  referenceSummable : Summable (fun n : ℕ => |referenceTrace n|)
  amplitude : ℂ → ℂ
  determinant : ℂ → ℂ
  determinantIdentity : ∀ z : ℂ, determinant z = amplitude z
  response : ℝ → ℝ
  responseDerivative : ℝ → ℝ
  hilbertSchmidtColumnNormSq : ℝ → ℝ
  scalarODE :
    ∀ a : ℝ, 0 < a →
      responseDerivative a = hilbertSchmidtColumnNormSq a * response a

/-- Contract matching premise-free principal prime-power reconstruction. -/
structure PrincipalAHVRPNT where
  primeStatistic : ℕ → TestFunction → ℝ
  zeroStatistic : TestFunction → ℝ
  reconstruction :
    ∀ f : TestFunction,
      Tendsto (fun X : ℕ => primeStatistic X f) atTop (𝓝 (zeroStatistic f))
  positiveZeroStatistic :
    ∀ f : TestFunction, (∀ t : ℝ, 0 ≤ f t) → 0 ≤ zeroStatistic f

/-- The five native exotic endpoints, bundled without asserting an inhabitant. -/
structure NativeEndpointBatch where
  qqrh : QQRHIdentification
  hvrBernstein : HVRBernsteinGrowth
  hvrResolvent : HVRPositiveResolvent
  principalAHVR : PrincipalAHVR
  principalAHVRPNT : PrincipalAHVRPNT

/- Historical scalar HVR packet interface, copied from
   GrandRHHVRPacketCellReadout.lean at e41aa1360b7ad56d3ce523bfedf5c8babdb6292d.
   This is a scalar packet, not an L2-valued packet. -/

abbrev HVRPacket := ℕ → ℕ → ℂ

def hvrPacketVariation (F : HVRPacket) (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), ‖F d j‖

def HVRPacketSubexponential (F : HVRPacket) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ d : ℕ,
        hvrPacketVariation F d ≤ C * Real.exp (ε * (d : ℝ))

/-- Historical hypotheses remain explicit; the new cell identification is
not supplied by the historical variation estimate. -/
structure MixedCirclePacketInput (R : ℕ → ℂ → ℂ) where
  packet : HVRPacket
  packetSubexp : HVRPacketSubexponential packet
  cellNorm_eq : ∀ m : ℕ, ‖packet m 0‖ = Real.sqrt (ZetaOdd.mixedCircleEnergy R m)

end ZetaOdd.HistoricalNative

namespace ZetaOdd.ATierableInputs

/- Exact AHVRPNT arithmetic definitions, with namespace adapted, from
   AHVRPrimeArithmetic.lean, AHVRPrimeMellin.lean and AHVRPrimeBoundary.lean,
   randogelist/AHVRPNT@03d04eadf1a3f54943ee2020a54492f552deaab7.
   Only mathematical interfaces are copied; upstream proofs are not asserted
   to have been imported or certified here. -/

def twistCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)

def principalIndicator (q : ℕ) : ℂ := if q = 1 then 1 else 0

def psiSum {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, twistCoeff χ n

def psiError {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  psiSum χ t - principalIndicator q * (t : ℂ)

def mellinIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (t : ℝ) : ℂ :=
  psiError χ t * (t : ℂ) ^ (-(s + 1))

def fullMellin {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  principalIndicator q + s * ∫ t in Ioi (1 : ℝ), mellinIntegrand χ s t

def RawCharacterEstimate {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop :=
  ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t ∈ Ioi (1 : ℝ),
    ‖psiError χ t‖ ≤ C * (L + Real.log t)^2 * t^(1/2 : ℝ)

/-- The concrete output of the historical AHVR-to-prime-estimate theorem,
not a new definition of full AHVR or a consequence of the sharp
zero-counting convergence alone. Constants can depend on the character. -/
def PrimitiveRawCharacterEstimates : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    RawCharacterEstimate χ

/-- All the currently recovered historical principal objects are optional.
The direct arithmetic route needs the characterwise estimates and the new
mixed-phase transfer; it does not artificially require the principal
QQRH, HVR or AHVRPNT objects. -/
structure HistoricalInputBatch where
  principal : ZetaOdd.HistoricalNative.NativeEndpointBatch
  characterwise : PrimitiveRawCharacterEstimates

/-- Actual determinant-dependent additive prime-power sum. -/
def mixedPrimeSum (m : ℕ) (X : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 0 ⌊X⌋₊,
    (ArithmeticFunction.vonMangoldt n : ℂ) * ZetaOdd.additivePhase m n

def mixedPrimeError (m : ℕ) (X : ℝ) : ℂ :=
  mixedPrimeSum m X - ZetaOdd.principalResidue m * (X : ℂ)

/-- New additive-phase centered transform, using exactly the determinant
phases and the principal residue from the compiled conditional receiver. -/
def mixedFullMellin (m : ℕ) (s : ℂ) : ℂ :=
  ZetaOdd.principalResidue m +
    s * ∫ X in Ioi (1 : ℝ), mixedPrimeError m X * (X : ℂ) ^ (-(s + 1))

/-- New actual mixed-phase estimate. It is not a historical A-Tier root. -/
def MixedPrimeBudget (B : ℕ → ℝ) : Prop :=
  (∀ m : ℕ, 0 ≤ B m) ∧
  ∀ (m : ℕ) (X : ℝ), 1 ≤ X →
    ‖mixedPrimeError m X‖ ≤ B m * Real.sqrt X * (1 + Real.log X)^2

/-- B-Tier Mellin provider: requires an actual finite budget and analytic
continuation, not an evaluation of a divergent prime-power series. -/
def ExactMixedMellinReadout (R : ℕ → ℂ → ℂ) : Prop :=
  ∀ (m : ℕ) (s : ℂ), (1 / 2 : ℝ) < s.re → R m s = mixedFullMellin m s

/-- The arithmetic-to-circle norm estimate derived on paper from the exact
Mellin identity and the mixed prime budget: the elementary integral is 164. -/
def CircleNormBudget (R : ℕ → ℂ → ℂ) (B : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, Real.sqrt (ZetaOdd.mixedCircleEnergy R m) ≤ 1 + 205 * B m

/-- New direct arithmetic obstruction rate; rationality forces a rate at
least 6 log 2, as derived on paper in A-Tierable-Axioms.txt. -/
def additiveObstructionRate : ℝ := 6 * Real.log 2

def RationalityForcesAdditiveBudgetGrowth (B : ℕ → ℝ) : Prop :=
  ∀ (q : ℚ), ZetaOdd.zetaSeven = (q : ℝ) →
    ∀ a : ℝ, 0 < a → a < additiveObstructionRate →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        Real.exp (a * (m : ℝ)) ≤ 1 + B m

/-- Cofinal strict rate below the rationality obstruction. For a finite
nonnegative budget, this is equivalent to liminf log(1+B_m)/m < 6 log 2.
This is the open admission, not a copied historical axiom. -/
def CofinalSubcriticalBudget (B : ℕ → ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ a < additiveObstructionRate ∧
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 + B m < Real.exp (a * (m : ℝ))

/-- Analytical providers for the stronger direct arithmetic route. The
rationality obstruction is a B-Tier derivation awaiting formalization. -/
structure AdditiveBudgetProviders (B : ℕ → ℝ) : Prop where
  budget : MixedPrimeBudget B
  obstruction : RationalityForcesAdditiveBudgetGrowth B

/-- Source-prepared receiver for the direct AHVRPNT growth obstruction.
The new growth admission is an explicit hypothesis, not a result of
PrimitiveRawCharacterEstimates alone. -/
theorem AHVRPNT_ZETA7_ADDITIVE_PHASE_GROWTH_OBSTRUCTION
    (B : ℕ → ℝ) (P : AdditiveBudgetProviders B)
    (growth : CofinalSubcriticalBudget B) :
    Irrational ZetaOdd.zetaSeven := by
  classical
  by_contra hirr
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hirr
  obtain ⟨a, ha, hr, hcofinal⟩ := growth
  obtain ⟨N, hlower⟩ := P.obstruction q hq a ha hr
  obtain ⟨m, hm, hupper⟩ := hcofinal N
  exact (not_lt_of_ge (hlower m hm)) hupper

/-- Scalar bridge to the already native-compiled circle receiver. The
concrete circle norm bound is an explicit B-Tier provider here. -/
theorem AHVRPNT_ZETA7_FROM_COFinal_MIXED_PRIME_BUDGET
    (R : ℕ → ℂ → ℂ) (P : ZetaOdd.CircleProviders R)
    (B : ℕ → ℝ) (budget : MixedPrimeBudget B)
    (circleBound : CircleNormBudget R B)
    (growth : ZetaOdd.CofinalSubexponential B) :
    Irrational ZetaOdd.zetaSeven := by
  apply ZetaOdd.irrationalOfNormAdmission R P
  intro ε hε C hC N
  have hC' : 0 < (207 : ℝ) * C := mul_pos (by norm_num) hC
  obtain ⟨m, hm, hsmall⟩ := growth ε hε (207 * C) hC' N
  have hnorm :
      1 + Real.sqrt (ZetaOdd.mixedCircleEnergy R m) ≤ 207 * (1 + B m) := by
    linarith [circleBound m, budget.1 m]
  refine ⟨m, hm, ?_⟩
  calc
    C * (1 + Real.sqrt (ZetaOdd.mixedCircleEnergy R m))
        ≤ C * (207 * (1 + B m)) :=
      mul_le_mul_of_nonneg_left hnorm hC.le
    _ = (207 * C) * (1 + B m) := by ring
    _ < Real.exp (ε * (m : ℝ)) := hsmall

end ZetaOdd.ATierableInputs
