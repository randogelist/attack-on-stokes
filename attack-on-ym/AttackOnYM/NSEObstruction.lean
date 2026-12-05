import MethbokeAddon.EhrenfestObstruction.Definitions
import SingularClosure.PhysicalEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Literal periodic NSE obstruction and canonical Fourierman interface

This module reuses the actual project NSE_B predicate, rather than inventing
an opaque proposition. Its provider is the existing NativeEhrenfest library
in PriorityBase/CanonicalIdentities. The mathematical obstruction is isolated
in AttackOnYM.Axioms; this file has no new research axiom.

Prepared source only. The maximal-front/continuation-to-Galerkin divergence
bridge remains a named explicit provider until formally derived.
-/

set_option autoImplicit false

open SingularClosure MeasureTheory
open scoped Interval

namespace AttackOnYM

noncomputable section

/-- Literal smooth-data, unforced, mean-zero periodic NSE at viscosity ν. -/
abbrev NSE_B_at (ν : ℝ) : Prop :=
  MethbokeAddon.EhrenfestObstruction.NSE_B ν

/-- Universal positive-viscosity three-torus statement. -/
def NSE_B_T3 : Prop :=
  ∀ ν : ℝ, 0 < ν → NSE_B_at ν

/-- A fixed actual smooth initial datum and positive viscosity with no
global smooth velocity/pressure pair in the native NSE contract. -/
structure ObstructedDatum where
  viscosity : ℝ
  viscosity_pos : 0 < viscosity
  datum : MethbokeAddon.EhrenfestObstruction.SmoothDatum
  no_global : ¬ ∃ (u : Velocity) (p : Pressure),
    GlobalSmoothNSE viscosity datum.val u p

theorem obstructed_datum_of_not_NSE_B_T3 (h : ¬ NSE_B_T3) :
    Nonempty ObstructedDatum := by
  classical
  by_contra hnone
  apply h
  intro ν hν
  change ∀ a : Field, SmoothSigmaZero a →
    ∃ (u : Velocity) (p : Pressure), GlobalSmoothNSE ν a u p
  intro a ha
  by_contra hbad
  exact hnone ⟨⟨ν, hν, ⟨a, ha⟩, hbad⟩⟩

/-- Exact cutoff n+1 and exact gradient-square readout of the canonical
Galerkin trajectory; canonicalEnstrophy is half the gradient-square sum. -/
def canonicalY (d : ObstructedDatum) (n : ℕ) (t : ℝ) : ℝ :=
  2 * MethbokeAddon.EhrenfestObstruction.canonicalEnstrophy
    d.viscosity d.viscosity_pos d.datum n t

/-- D_N = integral of squared enstrophy over one fixed finite time window. -/
def canonicalAction (d : ObstructedDatum) (T : ℝ) (n : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (canonicalY d n t)^2

/-- The receiving interface for the classical continuation and Galerkin
convergence argument. The datum and ν cannot vary with the cutoff. -/
structure FouriermanWitness (d : ObstructedDatum) where
  horizon : ℝ
  horizon_pos : 0 < horizon
  action_diverges : ∀ R : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    R < canonicalAction d horizon n

/-- B01 analytical provider. Not a new axiom and not asserted as proved. -/
def NSE_FOURIERMAN_DIVERGENCE_PROVIDER : Prop :=
  ∀ d : ObstructedDatum, Nonempty (FouriermanWitness d)

/-- M in the B-Tier inverse-curvature bound. Native physicalEnergy is
the squared L² norm, hence its square is the fourth power of the norm. -/
def inverseEnergyConstant (d : ObstructedDatum) : ℝ :=
  (physicalEnergy d.datum.val)^2 / (2 * d.viscosity)

end
end AttackOnYM
