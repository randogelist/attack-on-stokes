import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_TRANSCENDENCE_DEGREE.supplication_01.TrdegLower_uncompiled
import Mathlib.SetTheory.Cardinal.Basic

/-! Prepared theorem-backed provider; native elaboration is pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- The level-one trivial primitive character, with all positive weights,
embeds the natural numbers in the actual Dirichlet index type. -/
theorem kx06_index_cardinality_candidate : DirichletIndexCardinality := by
  let χ : PrimitiveDirichletCharacter :=
    ⟨1, by decide, 1, DirichletCharacter.isPrimitive_one_level_one⟩
  let f : ℕ → DirichletLIndex := fun n => ⟨χ, n+1, Nat.succ_le_succ (Nat.zero_le n)⟩
  have hf : Function.Injective f := by
    intro n m h
    have hw := congrArg DirichletLIndex.weight h
    change n+1 = m+1 at hw
    omega
  unfold DirichletIndexCardinality
  apply le_antisymm Cardinal.mk_le_aleph0
  simpa using (Cardinal.mk_le_of_injective hf)

end NumberTheory.FrontdoorSpecialisation2.Kings
