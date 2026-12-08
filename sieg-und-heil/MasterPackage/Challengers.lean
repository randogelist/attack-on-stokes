import Mathlib

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.ChallengerDefinitions

/-!
# Literal arithmetic challengers

This module gives literal arithmetic definitions for the two challenger slots
that were abstract in the first MASTER_PACKAGE source:

* Dickson for finite admissible positive-slope affine systems;
* the weighted fixed-shift Hardy--Littlewood prime-tuples conjecture.

The quantitative affine Hardy--Littlewood law is also recorded as an internal
sector statement.  No inhabitant of any conjecture is declared here.
-/

/-- One positive-slope affine form `n ↦ slope * n + intercept`. -/
structure AffineForm where
  slope : ℕ
  intercept : ℕ
deriving DecidableEq, Encodable

namespace AffineForm

def eval (L : AffineForm) (n : ℕ) : ℕ :=
  L.slope * n + L.intercept

end AffineForm

/-- A finite system of distinct affine forms. -/
structure FiniteAffineSystem where
  forms : Finset AffineForm
deriving Encodable

namespace FiniteAffineSystem

def Nonempty (S : FiniteAffineSystem) : Prop :=
  S.forms.Nonempty

def PositiveSlopes (S : FiniteAffineSystem) : Prop :=
  ∀ L ∈ S.forms, 0 < L.slope

/--
No local prime obstruction: for every prime modulus there is a residue class
on which none of the affine forms vanishes.
-/
def Admissible (S : FiniteAffineSystem) : Prop :=
  ∀ p : ℕ, p.Prime →
    ∃ r : ℕ, r < p ∧
      ∀ L ∈ S.forms, L.eval r % p ≠ 0

def Eligible (S : FiniteAffineSystem) : Prop :=
  S.Nonempty ∧ S.PositiveSlopes ∧ S.Admissible

/-- Literal simultaneous-primality predicate for one affine system. -/
def PrimePatternAt (S : FiniteAffineSystem) (n : ℕ) : Prop :=
  ∀ L ∈ S.forms, Nat.Prime (L.eval n)

/-- Product of von Mangoldt weights attached to the affine system at n. -/
def mangoldtProduct (S : FiniteAffineSystem) (n : ℕ) : ℝ :=
  S.forms.prod (fun L => ArithmeticFunction.vonMangoldt (L.eval n))

/-- Finite weighted correlation through the inclusive cutoff X. -/
def weightedCorrelation (S : FiniteAffineSystem) (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, S.mangoldtProduct n

/-- Number of residue classes modulo p killed by at least one affine form. -/
def localRootCount (S : FiniteAffineSystem) (p : ℕ) : ℕ := by
  classical
  exact ((Finset.range p).filter
    (fun r => ∃ L ∈ S.forms, L.eval r % p = 0)).card

/-- Standard Hardy--Littlewood local factor for a finite affine system. -/
def singularFactor (S : FiniteAffineSystem) (p : ℕ) : ℝ :=
  if p.Prime then
    (1 - (S.localRootCount p : ℝ) / (p : ℝ)) /
      ((1 - 1 / (p : ℝ)) ^ S.forms.card)
  else
    1

/-- Euler-product singular series. -/
def singularSeries (S : FiniteAffineSystem) : ℝ := by
  classical
  exact ∏' p : ℕ, S.singularFactor p

/-- The singular-series product converges as an infinite product. -/
def SingularSeriesConverges (S : FiniteAffineSystem) : Prop :=
  Multipliable (fun p : ℕ => S.singularFactor p)

/--
Quantitative affine Hardy--Littlewood law.  This is an internal master sector,
stronger than the qualitative Dickson challenger below.
-/
def AffineHardyLittlewoodConjecture : Prop :=
  ∀ S : FiniteAffineSystem, S.Eligible →
    S.SingularSeriesConverges ∧
      Tendsto
        (fun X : ℕ => S.weightedCorrelation X / (X : ℝ))
        atTop
        (𝓝 S.singularSeries)

/--
Literal qualitative Dickson conjecture: every eligible finite affine system
takes simultaneous prime values cofinally often.
-/
def DicksonConjecture : Prop :=
  ∀ S : FiniteAffineSystem, S.Eligible →
    ∀ R : ℕ, ∃ n : ℕ, R ≤ n ∧ S.PrimePatternAt n

end FiniteAffineSystem

/-- A finite set of fixed additive shifts. -/
structure ShiftPattern where
  shifts : Finset ℕ

namespace ShiftPattern

/-- Equal-slope affine realization of a fixed-shift pattern. -/
def toAffineSystem (H : ShiftPattern) : FiniteAffineSystem where
  forms := H.shifts.image (fun h => ⟨1, h⟩)

def Nonempty (H : ShiftPattern) : Prop :=
  H.shifts.Nonempty

def Admissible (H : ShiftPattern) : Prop :=
  H.toAffineSystem.Admissible

def weightedCorrelation (H : ShiftPattern) (X : ℕ) : ℝ :=
  H.toAffineSystem.weightedCorrelation X

def singularSeries (H : ShiftPattern) : ℝ :=
  H.toAffineSystem.singularSeries

def SingularSeriesConverges (H : ShiftPattern) : Prop :=
  H.toAffineSystem.SingularSeriesConverges

/--
Literal weighted fixed-shift Hardy--Littlewood prime-tuples conjecture:
for every nonempty admissible finite shift pattern, the normalized von Mangoldt
correlation tends to its singular series.
-/
def HardyLittlewoodFixedShiftConjecture : Prop :=
  ∀ H : ShiftPattern, H.Nonempty → H.Admissible →
    H.SingularSeriesConverges ∧
      Tendsto
        (fun X : ℕ => H.weightedCorrelation X / (X : ℝ))
        atTop
        (𝓝 H.singularSeries)

end ShiftPattern

end MasterPackage.ChallengerDefinitions
