import AttackOnCollatz.AHVRSupportDynamics
import LanglandsAssembly.AHVRPNTSharpCutoffClosure

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace AttackOnCollatz

/-!
# Literal analytic predicates for the AHVRPNT / Mazur Collatz spine

The earlier support modules deliberately used abstract proposition fields.  This
module instantiates those fields with explicit finite von-Mangoldt responses and
an explicit moving-H2 majorant contract.  None of the hard analytic predicates
is inhabited here.
-/

/-- Von Mangoldt weight restricted to starts whose orbit minimum is not one. -/
def badVonMangoldtWeight (n : ℕ) : ℝ :=
  if orbitMinimum n = 1 then 0 else ArithmeticFunction.vonMangoldt n

/-- Moving AHVR abscissa used by the literal sharp-cutoff package. -/
def ahvrSupportAbscissa (X : ℕ) : ℝ :=
  1 / 2 + LanglandsAssembly.AHVRPNTSharpCutoff.width X

/-- Total moving von-Mangoldt response at the AHVR abscissa. -/
def movingAllMangoldtMass (X : ℕ) : ℝ :=
  ∑ n ∈ starts X,
    ArithmeticFunction.vonMangoldt n *
      Real.rpow (n : ℝ) (-ahvrSupportAbscissa X)

/-- Bad-support part of the moving von-Mangoldt response. -/
def movingBadMangoldtMass (X : ℕ) : ℝ :=
  ∑ n ∈ starts X,
    badVonMangoldtWeight n *
      Real.rpow (n : ℝ) (-ahvrSupportAbscissa X)

/-- Normalized bad share of the moving AHVR response. -/
def movingBadSupportShare (X : ℕ) : ℝ :=
  movingBadMangoldtMass X / movingAllMangoldtMass X

/-- Cofinal vanishing of the literal moving bad-support share. -/
def AHVRMovingBadSupportZero : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ X₀ : ℕ,
    ∃ X : ℕ, X₀ ≤ X ∧ movingBadSupportShare X ≤ ε

/-- Truncated principal logarithmic-derivative mass to the right of one. -/
def poleAllMangoldtMass (z : ℝ) (X : ℕ) : ℝ :=
  ∑ n ∈ starts X,
    ArithmeticFunction.vonMangoldt n *
      Real.rpow (n : ℝ) (-(1 + z))

/-- Bad-support part of the truncated principal pole response. -/
def poleBadMangoldtMass (z : ℝ) (X : ℕ) : ℝ :=
  ∑ n ∈ starts X,
    badVonMangoldtWeight n *
      Real.rpow (n : ℝ) (-(1 + z))

/-- Normalized bad pole share at a positive displacement `z`. -/
def badPoleSupportShare (z : ℝ) (X : ℕ) : ℝ :=
  poleBadMangoldtMass z X / poleAllMangoldtMass z X

/-- Vanishing of the bad pole share for every sufficiently small positive
right displacement, with cofinal cutoff control. -/
def AHVRBadPoleShareZero : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ z₀ : ℝ, 0 < z₀ ∧
      ∀ z : ℝ, 0 < z → z ≤ z₀ → ∀ X₀ : ℕ,
        ∃ X : ℕ, X₀ ≤ X ∧ badPoleSupportShare z X ≤ ε

/-- Concrete receiving contract for the moving, dyadically masked two-point
AHVR estimate.  The analytic construction supplies a nonnegative majorant
which tends to zero and dominates the prime-minimum purity defect eventually. -/
structure CollatzMaskedMovingToeplitzH2 : Prop where
  defectMajorant : ℕ → ℝ
  majorant_nonneg : ∀ X : ℕ, 0 ≤ defectMajorant X
  majorant_tendsto_zero : Tendsto defectMajorant atTop (𝓝 0)
  purity_defect_le :
    ∀ᶠ X : ℕ in atTop,
      1 - primeMinimumPurityAt X ≤ defectMajorant X

/-- The concrete moving-H2 contract natively yields prime-minimum purity. -/
theorem primeMinimumPurity_of_maskedMovingToeplitzH2
    (hH2 : CollatzMaskedMovingToeplitzH2) :
    PrimeMinimumPurity := by
  intro ε hε
  have hsmall : ∀ᶠ X : ℕ in atTop, hH2.defectMajorant X < ε :=
    hH2.majorant_tendsto_zero.eventually (Iio_mem_nhds hε)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (hH2.purity_defect_le.and hsmall)
  refine ⟨X₀, ?_⟩
  intro X hX
  have hdefect := (hX₀ X hX).1
  have hmajorant := (hX₀ X hX).2
  linarith

/-- Literal instantiation of the abstract support statement bundle. -/
def literalAHVRSupportStatements : AHVRSupportStatements where
  movingBadSupportZero := AHVRMovingBadSupportZero
  badPoleShareZero := AHVRBadPoleShareZero
  maskedMovingToeplitzH2 := CollatzMaskedMovingToeplitzH2

/-- Remaining bridges for the literal analytic predicates.  The H2-to-purity
field is absent because it is proved natively above. -/
structure LiteralAHVRSupportBridge : Prop where
  movingToPrimeBad :
    AHVRMovingBadSupportZero → PrimeBadSupportCofinalZero
  poleToMoving :
    AHVRBadPoleShareZero → AHVRMovingBadSupportZero
  purityToPrimeBad :
    PrimeMinimumPurity → PrimeBadSupportCofinalZero

/-- Convert the reduced literal bridge into the generic support interface. -/
def LiteralAHVRSupportBridge.toAbstract
    (bridge : LiteralAHVRSupportBridge) :
    AHVRSupportBridge literalAHVRSupportStatements where
  movingToPrimeBad := bridge.movingToPrimeBad
  poleToMoving := bridge.poleToMoving
  maskedH2ToPurity := primeMinimumPurity_of_maskedMovingToeplitzH2
  purityToPrimeBad := bridge.purityToPrimeBad

/-- Literal moving-support closure. -/
theorem AHVRPNT_MAZUR_COLLATZ_LITERAL_SUPPORT_CLOSURE
    (bridge : LiteralAHVRSupportBridge)
    (hMazur : MazurBadDensityGap)
    (hVariance : FixedWindowVarianceRate)
    (hSupport : AHVRMovingBadSupportZero) :
    OrbitMinimumCollatz :=
  AHVRPNT_MAZUR_COLLATZ_SUPPORT_CLOSURE_NATIVE_RATE
    literalAHVRSupportStatements bridge.toAbstract hMazur hVariance hSupport

/-- Literal bad-pole-share closure. -/
theorem AHVRPNT_MAZUR_COLLATZ_LITERAL_POLE_CLOSURE
    (bridge : LiteralAHVRSupportBridge)
    (hMazur : MazurBadDensityGap)
    (hVariance : FixedWindowVarianceRate)
    (hPole : AHVRBadPoleShareZero) :
    OrbitMinimumCollatz :=
  AHVRPNT_MAZUR_COLLATZ_POLE_CLOSURE_NATIVE_RATE
    literalAHVRSupportStatements bridge.toAbstract hMazur hVariance hPole

/-- Literal moving masked Toeplitz-H2 closure. -/
theorem AHVRPNT_MAZUR_COLLATZ_LITERAL_H2_CLOSURE
    (bridge : LiteralAHVRSupportBridge)
    (hMazur : MazurBadDensityGap)
    (hVariance : FixedWindowVarianceRate)
    (hH2 : CollatzMaskedMovingToeplitzH2) :
    OrbitMinimumCollatz :=
  AHVRPNT_MAZUR_COLLATZ_H2_CLOSURE_NATIVE_RATE
    literalAHVRSupportStatements bridge.toAbstract hMazur hVariance hH2

end AttackOnCollatz
