import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# NATIVE_FRONT: relative exponential-discrepancy frontier

The core is an unconditional linear-algebra theorem for nested actual
Kähler differential spaces.  The external Schanuel rank theorem is not
declared as an axiom.  The separately named rank-identification adapter
takes that public donor statement explicitly until toolchain-compatible
replay is available.
-/

noncomputable section
namespace NumberTheory.NativeFront

open Module

section Linear
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

def frontier (D W : Submodule K M) : ℕ :=
  finrank K D - finrank K W

def collapse (D W W' : Submodule K M) : ℕ :=
  finrank K (D ⊓ W' : Submodule K M) - finrank K W

def creation (D D' W' : Submodule K M) : ℕ :=
  finrank K D' - finrank K (D ⊔ W' : Submodule K M)

def transportRank (D W' : Submodule K M) : ℕ :=
  finrank K (D ⊔ W' : Submodule K M) - finrank K W'

/-- The two rank-nullity decompositions and the balanced frontier identity.
Only the inclusions and finite-dimensionality of the larger observation
space are required. No number-theoretic conjecture is an input. -/
theorem relative_frontier_dimensions
    (D D' W W' : Submodule K M) [FiniteDimensional K D']
    (hD : D ≤ D') (hW : W ≤ D) (hWW : W ≤ W') (hW' : W' ≤ D') :
    frontier D W = transportRank D W' + collapse D W W' ∧
    frontier D' W' = transportRank D W' + creation D D' W' ∧
    frontier D' W' + collapse D W W' =
      frontier D W + creation D D' W' := by
  letI : FiniteDimensional K D := Submodule.finiteDimensional_of_le hD
  letI : FiniteDimensional K W' := Submodule.finiteDimensional_of_le hW'
  have hi : finrank K W ≤ finrank K (D ⊓ W' : Submodule K M) :=
    Submodule.finrank_mono (le_inf hW hWW)
  have hs : finrank K (D ⊔ W' : Submodule K M) ≤ finrank K D' :=
    Submodule.finrank_mono (sup_le hD hW')
  have hj : finrank K W' ≤ finrank K (D ⊔ W' : Submodule K M) :=
    Submodule.finrank_mono le_sup_right
  have hw : finrank K W ≤ finrank K D := Submodule.finrank_mono hW
  have hw' : finrank K W' ≤ finrank K D' := Submodule.finrank_mono hW'
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq D W'
  simp only [frontier, transportRank, collapse, creation]
  exact ⟨by omega, by omega, by omega⟩

end Linear

open KaehlerDifferential

abbrev DifferentialSpace := KaehlerDifferential ℚ ℂ

/-- Precisely the published exponential discrepancy, defined on this
package's native Mathlib version. -/
def discrepancy (z : ℂ) : DifferentialSpace :=
  D ℚ ℂ z - (Complex.exp z)⁻¹ • D ℚ ℂ (Complex.exp z)

/-- Span of differentials of the finite value/exponential observations. -/
def observationSpace (s : Finset ℂ) : Submodule ℂ DifferentialSpace :=
  Submodule.span ℂ ((fun z : ℂ => D ℚ ℂ z) ''
    ((↑s : Set ℂ) ∪ Complex.exp '' (↑s : Set ℂ)))

/-- Exponential constraints as actual Kähler differential vectors. -/
def constraintSpace (s : Finset ℂ) : Submodule ℂ DifferentialSpace :=
  Submodule.span ℂ (discrepancy '' (↑s : Set ℂ))

theorem observationSpace_mono {s t : Finset ℂ} (h : s ⊆ t) :
    observationSpace s ≤ observationSpace t := by
  apply Submodule.span_mono
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨z, ?_, rfl⟩
  rcases hz with hz | ⟨w, hw, rfl⟩
  · exact Or.inl (h hz)
  · exact Or.inr ⟨w, h hw, rfl⟩

theorem constraintSpace_mono {s t : Finset ℂ} (h : s ⊆ t) :
    constraintSpace s ≤ constraintSpace t := by
  apply Submodule.span_mono
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, h hz, rfl⟩

theorem constraint_le_observation (s : Finset ℂ) :
    constraintSpace s ≤ observationSpace s := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z, hz, rfl⟩
  have h1 : D ℚ ℂ z ∈ observationSpace s :=
    Submodule.subset_span ⟨z, Or.inl hz, rfl⟩
  have h2 : D ℚ ℂ (Complex.exp z) ∈ observationSpace s :=
    Submodule.subset_span ⟨Complex.exp z, Or.inr ⟨z, hz, rfl⟩, rfl⟩
  exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ h2)

instance (s : Finset ℂ) : FiniteDimensional ℂ (observationSpace s) := by
  apply FiniteDimensional.span_of_finite
  exact ((s.finite_toSet.union (s.finite_toSet.image Complex.exp)).image _)

def nativeDimension (s : Finset ℂ) : ℕ :=
  frontier (observationSpace s) (constraintSpace s)

/-- NATIVE_FRONT: actual exponential-discrepancy space extension.
The transported rank, collapsed dimensions and created dimensions are
computed from the actual observation and discrepancy subspaces. -/
theorem NATIVE_FRONT (s t : Finset ℂ) (hst : s ⊆ t) :
    nativeDimension s =
      transportRank (observationSpace s) (constraintSpace t) +
        collapse (observationSpace s) (constraintSpace s) (constraintSpace t) ∧
    nativeDimension t =
      transportRank (observationSpace s) (constraintSpace t) +
        creation (observationSpace s) (observationSpace t) (constraintSpace t) ∧
    nativeDimension t +
      collapse (observationSpace s) (constraintSpace s) (constraintSpace t) =
      nativeDimension s +
        creation (observationSpace s) (observationSpace t) (constraintSpace t) := by
  exact relative_frontier_dimensions _ _ _ _
    (observationSpace_mono hst) (constraint_le_observation s)
    (constraintSpace_mono hst) (constraint_le_observation t)

/-- The zero-base specialization: the transported rank vanishes and
the entire target frontier is the creation term. -/
theorem NATIVE_FRONT_zero_base (t : Finset ℂ) :
    nativeDimension t =
      creation (observationSpace ∅) (observationSpace t) (constraintSpace t) := by
  have hzero : observationSpace (∅ : Finset ℂ) = ⊥ := by
    simp only [observationSpace, Finset.coe_empty, Set.image_empty, Set.union_empty,
      Submodule.span_empty]
  unfold nativeDimension frontier creation
  rw [hzero, bot_sup_eq]

/-- Fixed observation space: no new directions are created, and every
additional independent constraint removes one frontier dimension. -/
theorem NATIVE_FRONT_fixed_observations (s t : Finset ℂ) (hst : s ⊆ t)
    (hD : observationSpace s = observationSpace t) :
    nativeDimension t +
        (finrank ℂ (constraintSpace t) - finrank ℂ (constraintSpace s)) =
      nativeDimension s := by
  have h := (NATIVE_FRONT s t hst).2.2
  unfold collapse creation at h
  rw [hD, inf_of_le_right (constraint_le_observation t),
    sup_eq_left.mpr (constraint_le_observation t), Nat.sub_self, Nat.add_zero] at h
  exact h

/-- The precise external rank input identifies the native frontier with
the public numerical surplus. No external result is silently postulated. -/
theorem CX_OPEN_AI_FRONT_rank_adapter (s : Finset ℂ) (d r : ℕ)
    (hD : finrank ℂ (observationSpace s) = d)
    (hW : finrank ℂ (constraintSpace s) = r) :
    nativeDimension s = d - r := by
  simp [nativeDimension, frontier, hD, hW]

#print axioms relative_frontier_dimensions
#print axioms NATIVE_FRONT
#print axioms NATIVE_FRONT_zero_base
#print axioms NATIVE_FRONT_fixed_observations
#print axioms CX_OPEN_AI_FRONT_rank_adapter

end NumberTheory.NativeFront
