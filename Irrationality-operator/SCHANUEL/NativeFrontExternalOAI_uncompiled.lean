/-!
# NATIVE_FRONT: pinned public-donor attachment (Lean 4.34.1)

This source is intentionally outside the 4.33 NativeFront library. It is
a prepared receiver for a compatible OpenAI checkout at commit
0a7d702ba75d (Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612).
The core SCHANUEL.NativeFront must be replayed in that same toolchain.
No assumption or axiom is introduced to fill the version boundary.
-/
import SCHANUEL.NativeFront
import OAI.NumberTheory.Transcendence.Schanuel.Discrepancy
import OAI.NumberTheory.Transcendence.Fields.Kaehler

noncomputable section
namespace NumberTheory.NativeFront.ExternalOAI

open Module
open OAI.NumberTheory.Transcendence

def observations (s : Finset ℂ) : Set ℂ :=
  (↑s : Set ℂ) ∪ Complex.exp '' (↑s : Set ℂ)

theorem observation_rank (s : Finset ℂ) :
    Module.rank ℂ (observationSpace s) =
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (observations s)) := by
  exact Fields.rank_dSpan ℚ (observations s)

theorem discrepancy_rank (s : Finset ℂ) :
    finrank ℂ (constraintSpace s) =
      finrank ℚ (Submodule.span ℚ (↑s : Set ℂ)) := by
  classical
  let z : s → ℂ := fun a => a.val
  have hz : Set.range z = (↑s : Set ℂ) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact a.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hd : Set.range (Schanuel.discrepancy ∘ z) =
      discrepancy '' (↑s : Set ℂ) := by
    rw [Set.range_comp, hz]
    rfl
  have h := Schanuel.finrank_span_discrepancy s z
  rw [hd, hz] at h
  exact h

theorem CX_OPEN_AI_FRONT_rank_identity (s : Finset ℂ) :
    nativeDimension s =
      Cardinal.toNat (Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (observations s))) -
        finrank ℚ (Submodule.span ℚ (↑s : Set ℂ)) := by
  have hobs : finrank ℂ (observationSpace s) =
      Cardinal.toNat (Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (observations s))) :=
    congrArg Cardinal.toNat (observation_rank s)
  rw [nativeDimension, frontier, hobs, discrepancy_rank]

/-- OpenAI numerical surplus specialized recovered from the actual
native relative frontier, with the public discrepancy rank imported. -/
theorem NATIVE_FRONT_public_specialization (s : Finset ℂ) :
    creation (observationSpace ∅) (observationSpace s) (constraintSpace s) =
      Cardinal.toNat (Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (observations s))) -
        finrank ℚ (Submodule.span ℚ (↑s : Set ℂ)) := by
  rw [← NATIVE_FRONT_zero_base, CX_OPEN_AI_FRONT_rank_identity]

#print axioms observation_rank
#print axioms discrepancy_rank
#print axioms CX_OPEN_AI_FRONT_rank_identity
#print axioms NATIVE_FRONT_public_specialization

end NumberTheory.NativeFront.ExternalOAI
