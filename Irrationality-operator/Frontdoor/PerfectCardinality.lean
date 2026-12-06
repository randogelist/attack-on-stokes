import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Analysis.Real.Cardinality

/-!
# FRONTDOOR: cardinality from perfectness

Prepared source candidate; not natively compiled in this work batch.

The APIs below were inspected in the Mathlib source at revision
`db584cd6d46c92f209a44c0f1c829460d327499d`.
Perfectness and nonemptiness supply the Cantor-space injection, so the
FRONTDOOR topology certificate need not assume continuum cardinality.
-/

namespace NumberTheory.Frontdoor

/-- Every nonempty perfect subset of the reals has cardinality continuum. -/
theorem cardinality_eq_continuum_of_perfect {C : Set ℝ}
    (hC : Perfect C) (hne : C.Nonempty) :
    Cardinal.mk {x : ℝ // x ∈ C} = Cardinal.continuum := by
  obtain ⟨f, hfC, _, hf⟩ := hC.exists_nat_bool_injection hne
  let g : (ℕ → Bool) → {x : ℝ // x ∈ C} :=
    fun a => ⟨f a, hfC ⟨a, rfl⟩⟩
  have hg : Function.Injective g := by
    intro a b hab
    apply hf
    exact congrArg Subtype.val hab
  have hcantor : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
    rw [← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat,
      Cardinal.two_power_aleph0]
  apply le_antisymm
  · calc
      Cardinal.mk {x : ℝ // x ∈ C} ≤ Cardinal.mk ℝ :=
        Cardinal.mk_subtype_le (fun x : ℝ => x ∈ C)
      _ = Cardinal.continuum := Cardinal.mk_real
  · calc
      Cardinal.continuum = Cardinal.mk (ℕ → Bool) := hcantor.symm
      _ ≤ Cardinal.mk {x : ℝ // x ∈ C} := Cardinal.mk_le_of_injective hg

end NumberTheory.Frontdoor
