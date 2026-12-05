import GoldbachConjecture.FiniteCore
import LanglandsAssembly.UniversalGrandRHBridge
import LanglandsAssembly.PoissonLelongCore

set_option autoImplicit false
noncomputable section

open scoped BigOperators Topology
open MeasureTheory

namespace GoldbachConjecture.QuarterScaleArithmetic

open FiniteCore LanglandsAssembly

/-- Literal eventual binary Goldbach, with no numerical threshold asserted. -/
def EventualStrongGoldbach : Prop :=
  ∃ X : ℕ, ∀ N : ℕ, 4 ≤ N → 2 ∣ N → X ≤ N → HasPrimePair N

/-- Forward coverage of all actual primitive Dirichlet open-strip zeros.
The abstract universal family is not automatically known to have this coverage. -/
def DirichletCoverage (U : UniversalCompletedLFamily) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∃ L : U.Object, ∀ ρ : ℂ,
      0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction χ ρ = 0 →
      U.nontrivialZero L ρ

/-- Restriction to literal Dirichlet GRH; no cross-family axiom needed. -/
theorem primitiveGRH_of_universal
    {U : UniversalCompletedLFamily}
    (hcover : DirichletCoverage U) (hRH : UNIVERSAL_RH_PLUS U) :
    PoissonLelong.PrimitiveDirichletGRH := by
  intro q _ χ hp ρ h0 h1 hz
  obtain ⟨L, hL⟩ := hcover q χ hp
  exact hRH L ρ (hL ρ h0 h1 hz)

def e (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

/-- Actual prime sum, not a von Mangoldt sum. -/
def primeExponentialSum (N : ℕ) (α : ℝ) : ℂ := by
  classical
  exact ∑ p ∈ (Finset.range N).filter Nat.Prime,
    (Real.log (p : ℝ) : ℂ) * e ((p : ℝ) * α)

def binaryIntegrand (N : ℕ) (α : ℝ) : ℝ :=
  (primeExponentialSum N α ^ 2 * e (-(N : ℝ) * α)).re

def quarterCutoff (N : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ ((1 : ℝ) / 4)⌋₊

def period : Set ℝ := Set.Ico 0 1

/-- Denominator-adapted arcs on the torus, represented in [0,1).
Integer translates handle the arc around 0=1. -/
def majorArcs (N : ℕ) : Set ℝ :=
  period ∩ {α : ℝ | ∃ q a : ℕ,
    1 ≤ q ∧ q ≤ quarterCutoff N ∧ a < q ∧ Nat.Coprime a q ∧
    ∃ k : ℤ, |α - (a : ℝ) / (q : ℝ) - (k : ℝ)| ≤
      (quarterCutoff N : ℝ) / ((q : ℝ) * (N : ℝ))}

def minorArcs (N : ℕ) : Set ℝ := period \ majorArcs N

def majorContribution (N : ℕ) : ℝ :=
  ∫ α in majorArcs N, binaryIntegrand N α

def minorContribution (N : ℕ) : ℝ :=
  ∫ α in minorArcs N, binaryIntegrand N α

/-- The absolutely convergent classical twin-prime constant product.
Convergence and its use in the major term belong to the analytic adapter. -/
def twinPrimeConstant : ℝ := by
  classical
  exact ∏' p : ℕ, if p.Prime ∧ 2 < p then
    1 - 1 / (((p : ℝ) - 1) ^ 2) else 1

def singularSeries (N : ℕ) : ℝ := by
  classical
  exact 2 * twinPrimeConstant *
    ∏ p ∈ N.divisors.filter (fun p => p.Prime ∧ 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2)

def mainTerm (N : ℕ) : ℝ := (N : ℝ) * singularSeries N

def predictedTotal (N : ℕ) : ℝ := mainTerm N + minorContribution N

/-- Exact Fourier coefficient and decomposition into complementary arcs. -/
def BinaryFourierSplit : Prop :=
  ∀ N : ℕ, 4 ≤ N → 2 ∣ N →
    weightedCount N = majorContribution N + minorContribution N

/-- Explicit epsilon-uniform tail bound; the threshold and constant may
depend on epsilon, but not on the even integer N. -/
def QuarterScaleError (F H : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ X : ℕ,
    ∀ N : ℕ, 4 ≤ N → 2 ∣ N → X ≤ N →
      |F N - H N| ≤ C * (N : ℝ) ^ ((3 : ℝ) / 4 + ε)

def QuarterScaleMajorArcEstimate : Prop :=
  QuarterScaleError majorContribution mainTerm

/-- Positive lower-bound margin with arbitrary positive power separation. -/
def QuarterScaleMargin (H : ℕ → ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ c : ℝ, 0 < c ∧ ∃ X : ℕ,
    ∀ N : ℕ, 4 ≤ N → 2 ∣ N → X ≤ N →
      c * (N : ℝ) ^ ((3 : ℝ) / 4 + η) ≤ H N

/-- The sole remaining arithmetic certificate in the covered Universal RH
route. This predicate is an input, never a global axiom. -/
def GOLDBACH_QUARTER_SCALE_MINOR_ARC_MARGIN : Prop :=
  QuarterScaleMargin predictedTotal

end GoldbachConjecture.QuarterScaleArithmetic
