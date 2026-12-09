import RamanujansPackage.Spine.AX02_RS_QuadraticReadout

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology BigOperators Interval
open LanglandsAssembly
open LanglandsAssembly.AHVRPNTSharpCutoff
open LanglandsAssembly.PoissonLelongTopLevel

namespace RamanujansPackage

/-!
Shared literal bridge contracts. Definitions moved verbatim from the original
WX01/WA01/WA02/WA03 modules so the axiom-assisted spine does not need to
elaborate the unfinished analytical proof bodies. The strict receivers
continue to use exactly these same definitions.
-/

/-- A channel uses one fixed actual primitive character and one fixed
compact test. No cutoff-dependent choice of the character is allowed. -/
structure LiteralDirichletTest where
  q : ℕ
  q_ne_zero : NeZero q
  character : DirichletCharacter ℂ q
  primitive : letI : NeZero q := q_ne_zero; character.IsPrimitive
  test : TestFunction

def LiteralDirichletTest.sequence (d : LiteralDirichletTest) (X : ℕ) : ℝ :=
  primeStatistic d.character X d.test

/-- WX01: candidate direct arithmetic transport, NOT an inhabited provider.
For each fixed compact RS test, a finite family of fixed Dirichlet tests
and one bounded residual dominate all cutoffs. The tests may depend on the
RS datum and test, but never on X. This is sufficient, not claimed necessary.
It is intentionally stated on actual finite arithmetic statistics, without
Ramanujan, an RS reconstruction premise, or a zero-line conclusion. -/
def DirichletRSTestTransport (F : RSFamily) : Prop :=
  ∀ (π : F.Representation) (f : TestFunction),
    ∃ (m : ℕ) (d : Fin m → LiteralDirichletTest) (E : ℝ),
      0 ≤ E ∧ ∀ X : ℕ,
        |rsStatistic (F.datum π) X f| ≤
          E + ∑ i : Fin m, |(d i).sequence X|

def RSWeakTestBound (F : RSFamily) : Prop :=
  ∀ (π : F.Representation) (f : TestFunction),
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X : ℕ,
      |rsStatistic (F.datum π) X f| ≤ B

/-- WA01: actual compact-test functional on a pole-free interval. The
existing Langlands compactWeightedCLM/sign-approximation construction is the
intended provider; extension to this actual RS response is not yet supplied. -/
structure RSCompactDuality (D : RSData) (I : SafeInterval D) where
  test : BoundedContinuousFunction ℝ ℝ → TestFunction
  functional : ℕ → BoundedContinuousFunction ℝ ℝ →L[ℝ] ℝ
  evaluate : ∀ X g, functional X g = rsStatistic D X (test g)
  norm_control : ∀ X : ℕ, 2 ≤ X →
    intervalL1 I (rsResponse D X) ≤ Real.pi * ‖functional X‖

/-- For X >= 2, this is X^(1/2 + 1/sqrt(log X)). -/
def cutoffScale (X : ℕ) : ℝ :=
  Real.sqrt (X : ℝ) * Real.exp (Real.sqrt (Real.log (X : ℝ)))

def normalizedCoeff (D : RSData) (X : ℕ) : ℝ :=
  D.coeff X / cutoffScale X

def jumpMode (X : ℕ) (t : ℝ) : ℝ :=
  Real.cos (t * Real.log (X : ℝ))

/-- Literal remainder after subtracting the new coefficient at X. A future
WA proof estimates this defined function from the change of abscissa,
absolute Euler convergence, and completion/pole corrections. -/
def jumpResidual (D : RSData) (X : ℕ) (t : ℝ) : ℝ :=
  rsResponse D X t - rsResponse D (X - 1) t +
    normalizedCoeff D X * jumpMode X t

/-- Explicit analytic inputs for the L1 triangle argument. These do not
contain either a bound on normalizedCoeff or a Ramanujan premise. -/
structure JumpIntegrability (D : RSData) (I : SafeInterval D) (X : ℕ) : Prop where
  current : Integrable (fun t => |rsResponse D X t|)
    (volume.restrict (Set.Icc I.left I.right))
  previous : Integrable (fun t => |rsResponse D (X - 1) t|)
    (volume.restrict (Set.Icc I.left I.right))
  mode : Integrable (fun t => |jumpMode X t|)
    (volume.restrict (Set.Icc I.left I.right))
  residual : Integrable (fun t => |jumpResidual D X t|)
    (volume.restrict (Set.Icc I.left I.right))

structure JumpAnalysis (D : RSData) (I : SafeInterval D) : Prop where
  integrable : ∀ X : ℕ, 3 ≤ X → JumpIntegrability D I X
  modeLower : ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 3 ≤ X →
    c ≤ intervalL1 I (jumpMode X)
  residualBound : ∃ E : ℝ, 0 ≤ E ∧ ∀ X : ℕ, 3 ≤ X →
    intervalL1 I (jumpResidual D X) ≤ E

def RSCoefficientBound (D : RSData) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 3 ≤ X → |normalizedCoeff D X| ≤ C

/-- WA03a: finite consecutive power-trace block recovery. Group repeated
parameters, invert the Vandermonde matrix on distinct nonzero parameters,
then replace the block sum by its maximum times the block length.
This construction remains to be formalized. -/
def SatakeBlockRecovery (F : RSFamily) : Prop :=
  ∀ (π : F.Representation) (v : F.Place π),
    ∃ (d : ℕ) (A : ℝ), 0 < d ∧ 0 < A ∧
      ∀ (k : ℕ) (j : Fin (F.satake π v).rank),
        ∃ r : ℕ, r < d ∧
          ‖(F.satake π v).alpha j‖ ^ (2 * k) ≤
            A * traceEnergy (F.satake π v) (k + r)

/-- WA03b: elementary square-root/subexponential cutoff-scale estimate.
It includes the prime-power index domain for the cutoff receiver. -/
def PrimePowerScaleEnvelope : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (d : ℕ) (ε : ℝ), 0 < ε →
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 2 ≤ k →
      ∀ r : ℕ, r < d →
        3 ≤ p ^ (k + r) ∧
        cutoffScale (p ^ (k + r)) ≤
          B * Real.exp ((k : ℝ) * (Real.log (p : ℝ) / 2 + ε))

def SatakeQuarterGrowth (S : SatakeDatum) : Prop :=
  ∀ (j : Fin S.rank) (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
      ‖S.alpha j‖ ^ (2 * k) ≤
        C * Real.exp ((k : ℝ) * (Real.log S.q / 2 + ε))

end RamanujansPackage
