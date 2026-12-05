import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Yang–Mills physical receiving interface

AX02 is a typed structural premise, not a global assertion of continuum
quantum Yang–Mills existence. A provider must match the full physical
gauge-invariant Hilbert space (here its real form for real observables),
vacuum, and Euclidean semigroup. The actual field reconstruction and
identification with YM on R^4 are separate open obligations.

This interface uses semigroup quadratic forms rather than an unbounded
Hamiltonian domain. For a correctly identified nonnegative self-adjoint
Hamiltonian, the spectral theorem identifies the stated mass-gap condition
with a strictly positive lower spectral edge off the vacuum.
-/

set_option autoImplicit false

open MeasureTheory

namespace AttackOnYM

universe u v

/-- Real physical Euclidean transfer interface, with the full vacuum fixed
space specified. No existence of a physical realization is assumed globally. -/
structure YMTransfer (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] where
  vacuum : H
  vacuum_unit : ‖vacuum‖ = 1
  transfer : ℝ → H →L[ℝ] H
  transfer_zero : ∀ w : H, transfer 0 w = w
  semigroup : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ w : H,
    transfer (s + t) w = transfer s (transfer t w)
  strongly_continuous : ∀ w : H,
    ContinuousOn (fun t : ℝ => transfer t w) (Set.Ici 0)
  contraction : ∀ t : ℝ, 0 ≤ t → ∀ w : H, ‖transfer t w‖ ≤ ‖w‖
  symmetric : ∀ t : ℝ, 0 ≤ t → ∀ w z : H,
    inner ℝ (transfer t w) z = inner ℝ w (transfer t z)
  positive : ∀ t : ℝ, 0 ≤ t → ∀ w : H,
    0 ≤ inner ℝ w (transfer t w)
  vacuum_fixed : ∀ t : ℝ, 0 ≤ t → transfer t vacuum = vacuum
  unique_fixed_space : ∀ w : H,
    (∀ t : ℝ, 0 ≤ t → transfer t w = w) → ∃ c : ℝ, w = c • vacuum
  nonvacuum : ∃ w : H, w ≠ 0 ∧ inner ℝ w vacuum = 0

namespace YMTransfer

variable {H : Type u} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A spectral lower bound stated as the Euclidean correlation bound. -/
def GapLowerBound (Y : YMTransfer H) (Δ : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ w : H, inner ℝ w Y.vacuum = 0 →
    inner ℝ w (Y.transfer t w) ≤ Real.exp (-(t * Δ)) * ‖w‖^2

def HasMassGap (Y : YMTransfer H) : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧ Y.GapLowerBound Δ

def MassGapObstruction (Y : YMTransfer H) : Prop :=
  ¬ Y.HasMassGap

end YMTransfer

/-- AX02 Markov readout at one fixed positive physical time.
The state map must be the normalized centered indicator in the complete
physical realization. The identity below is the required exact readout,
not an assertion that an arbitrary classical measure is the YM vacuum.

The vacuum and joint equilibrium laws are actual measures; both marginals
and reversibility are explicit. The normalized-indicator properties are
providers to be derived from the physical Markov realization. -/
structure YMMarkovInterface {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Y : YMTransfer H)
    (X : Type v) [MeasurableSpace X] where
  tau : ℝ
  tau_pos : 0 < tau
  vacuumLaw : Measure X
  jointLaw : Measure (X × X)
  vacuum_probability : vacuumLaw Set.univ = 1
  joint_probability : jointLaw Set.univ = 1
  first_marginal : Measure.map Prod.fst jointLaw = vacuumLaw
  second_marginal : Measure.map Prod.snd jointLaw = vacuumLaw
  reversible : Measure.map Prod.swap jointLaw = jointLaw
  eventState : Set X → H
  event_unit : ∀ S : Set X, MeasurableSet S →
    0 < (vacuumLaw S).toReal → (vacuumLaw S).toReal < 1 →
    ‖eventState S‖ = 1
  event_orthogonal : ∀ S : Set X, MeasurableSet S →
    0 < (vacuumLaw S).toReal → (vacuumLaw S).toReal < 1 →
    inner ℝ (eventState S) Y.vacuum = 0
  event_correlation : ∀ S : Set X, MeasurableSet S →
    0 < (vacuumLaw S).toReal → (vacuumLaw S).toReal < 1 →
    1 - inner ℝ (eventState S) (Y.transfer tau (eventState S)) =
      (jointLaw (S ×ˢ Sᶜ)).toReal /
        ((vacuumLaw S).toReal * (1 - (vacuumLaw S).toReal))

namespace YMMarkovInterface

variable {H : Type u} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]
  {Y : YMTransfer H} {X : Type v} [MeasurableSpace X]

noncomputable section

def eventMass (M : YMMarkovInterface Y X) (S : Set X) : ℝ :=
  (M.vacuumLaw S).toReal

def escapeMass (M : YMMarkovInterface Y X) (S : Set X) : ℝ :=
  (M.jointLaw (S ×ˢ Sᶜ)).toReal

def conductance (M : YMMarkovInterface Y X) (S : Set X) : ℝ :=
  M.escapeMass S / (M.eventMass S * (1 - M.eventMass S))

/-- The spectral side of the normalized indicator identity (B06).
This is a conditional receiving theorem, not a proof of AX02. -/
theorem gap_le_conductance (M : YMMarkovInterface Y X)
    {Δ : ℝ} (hgap : Y.GapLowerBound Δ) (S : Set X)
    (hS : MeasurableSet S) (hp : 0 < M.eventMass S)
    (hp1 : M.eventMass S < 1) :
    1 - Real.exp (-(M.tau * Δ)) ≤ M.conductance S := by
  have h := hgap M.tau M.tau_pos (M.eventState S)
    (M.event_orthogonal S hS hp hp1)
  have h' : inner ℝ (M.eventState S) (Y.transfer M.tau (M.eventState S))
      ≤ Real.exp (-(M.tau * Δ)) := by
    simpa only [M.event_unit S hS hp hp1, one_pow, mul_one] using h
  calc
    1 - Real.exp (-(M.tau * Δ)) ≤
        1 - inner ℝ (M.eventState S) (Y.transfer M.tau (M.eventState S)) :=
      sub_le_sub_left h' 1
    _ = M.conductance S := M.event_correlation S hS hp hp1

/-- Arbitrarily small normalized escape of nontrivial physical events
excludes every strictly positive physical correlation gap. -/
theorem no_mass_gap_of_small_conductance (M : YMMarkovInterface Y X)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∃ S : Set X,
      MeasurableSet S ∧ 0 < M.eventMass S ∧ M.eventMass S < 1 ∧
        M.conductance S < δ) :
    Y.MassGapObstruction := by
  rintro ⟨Δ, hΔ, hgap⟩
  have hexp : Real.exp (-(M.tau * Δ)) < 1 := by
    calc
      Real.exp (-(M.tau * Δ)) < Real.exp 0 :=
        Real.exp_lt_exp.mpr (neg_lt_zero.mpr (mul_pos M.tau_pos hΔ))
      _ = 1 := Real.exp_zero
  have hδ : 0 < 1 - Real.exp (-(M.tau * Δ)) := sub_pos.mpr hexp
  obtain ⟨S, hS, hp, hp1, hs⟩ := hsmall _ hδ
  exact (not_lt_of_ge (M.gap_le_conductance hgap S hS hp hp1)) hs

end
end YMMarkovInterface

end AttackOnYM
