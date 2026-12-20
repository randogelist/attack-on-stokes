import Lib.Weil.Unramified.HeckeGL

/-!
The stabilizer calculation adapts Lib/Weil/Unramified/HeckeGL.lean from the
compact GRH project by Levent Alpöge with Claude, copyright 2026 Anthropic,
PBC, Apache 2.0. See the compact project's NOTICE and LICENSE.

The action of GL on lines is already transitive. Transport that action
through the equivalence between invertible matrices and linear automorphisms.
-/

namespace RHRedPrimeRoot

open Matrix Module Finset Projectivization
universe u_1 u_5

open scoped Classical

theorem lineIndex {n : Type u_1} [Fintype n] {F : Type u_5}
    [Field F] [Finite F] (i : n) {H : Subgroup (GL n F)}
    (h : ∀ g, g ∈ H ↔ ∀ j ≠ i, g j i = 0) :
    H.index = ∑ j ∈ range (Fintype.card n), Nat.card F ^ j := by
  haveI : MulAction.IsPretransitive (LinearMap.GeneralLinearGroup F (n → F))
      (Projectivization F (n → F)) := MulAction.isPretransitive_of_is_two_pretransitive
  haveI : MulAction.IsPretransitive (GL n F) (Projectivization F (n → F)) := by
    refine .of_smul_eq (GeneralLinearGroup.toLin (n := n) (R := F)).symm ?_
    intro c x
    obtain ⟨g, rfl⟩ := (GeneralLinearGroup.toLin (n := n) (R := F)).surjective c
    rw [MulEquiv.symm_apply_apply] <;> rfl
  exact (H.ext (by
    simp [mk_eq_mk_iff', funext_iff, Units.smul_def, ite_eq_iff', forall_and]
    grind)).substr ((MulAction.index_stabilizer_of_transitive (GL n F)
      (Projectivization.mk F (Pi.single i 1) (by simp))).trans (card_of_finrank _ _ (finrank_pi _)))

end RHRedPrimeRoot
