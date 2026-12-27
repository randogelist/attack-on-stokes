import FRONTIER10C.BorelPartition.Spine.Partitions

/-! Cofinal blocks and diagonal avoidance. -/

namespace FRONTIER10C.BorelPartition

open TopologicalSpace

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Alphabet for the nth block of the singular cardinal. -/
abbrev Blocks (n : ℕ) : Type :=
  (Cardinal.aleph (n : Ordinal.{0})).out

/-- Countably many finite alephs suffice to index the entire alphabet. -/
theorem blocks_size :
    Cardinal.aleph Ordinal.omega0 ≤ Cardinal.mk (Sigma Blocks) := by
  have hB (n : ℕ) :
      Cardinal.aleph (n : Ordinal.{0}) ≤ Cardinal.mk (Sigma Blocks) := by
    calc
      _ = Cardinal.mk (Blocks n) := (Cardinal.mk_out (Cardinal.aleph (n : Ordinal.{0}))).symm
      _ ≤ _ := Cardinal.mk_le_of_injective (f := @Sigma.mk ℕ Blocks n) sigma_mk_injective
  obtain ⟨o, ho⟩ := Cardinal.mem_range_aleph_iff.mpr
    ((Cardinal.aleph0_le_aleph _).trans (hB 0))
  rw [← ho]
  apply Cardinal.aleph_le_aleph.mpr
  apply Ordinal.omega0_le.mpr
  intro n
  exact Cardinal.aleph_le_aleph.mp ((hB n).trans ho.symm.le)

/-- A countable sequence escapes any doubly indexed family of countable
alphabets at the first singular aleph. No topology is needed here. -/
theorem diagonal {I : Type}
    (hI : Cardinal.mk I = Cardinal.aleph Ordinal.omega0)
    (A : (I × I) → Set I) (hA : ∀ i, (A i).Countable) :
    ∃ x : ℕ → I, ∀ i, ∃ n : ℕ, x n ∉ A i := by
  classical
  let B := Blocks
  have hsize : Cardinal.aleph Ordinal.omega0 ≤ Cardinal.mk (Sigma B) := blocks_size
  have hprod : Cardinal.mk (I × I) ≤ Cardinal.mk (Sigma B) :=
    (bp_prod_le (J := I) (K := I) hI le_rfl le_rfl).trans (hI.le.trans hsize)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hprod
  letI : Nonempty I := Cardinal.mk_ne_zero_iff.mp (by
    rw [hI]
    exact (Cardinal.aleph_pos _).ne')
  let r : Sigma B → I × I := Function.invFun e
  have hr : Function.Surjective r := Function.invFun_surjective e.injective
  let U (n : ℕ) : Set I := ⋃ j : B n, A (r ⟨n, j⟩)
  have hsmall (n : ℕ) : Cardinal.mk ↥(U n) < Cardinal.mk I := by
    calc
      _ ≤ Cardinal.sum (fun j : B n => Cardinal.mk ↥(A (r ⟨n, j⟩))) :=
        Cardinal.mk_iUnion_le_sum_mk (f := fun j : B n => A (r ⟨n, j⟩))
      _ ≤ Cardinal.sum (fun _ : B n => Cardinal.aleph0) :=
        Cardinal.sum_le_sum _ _ (fun j => (hA (r ⟨n, j⟩)).le_aleph0)
      _ = Cardinal.mk (B n) * Cardinal.aleph0 := Cardinal.sum_const' _ _
      _ = Cardinal.aleph (n : Ordinal.{0}) := by
        dsimp only [B, Blocks]
        rw [Cardinal.mk_out, Cardinal.aleph_mul_aleph0]
      _ < Cardinal.mk I := by
        rw [hI]
        exact Cardinal.aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 n)
  have avoid (n : ℕ) : ∃ t : I, t ∉ U n := by
    by_contra! h
    have hu : U n = Set.univ := Set.eq_univ_of_forall h
    have hl := hsmall n
    rw [hu, Cardinal.mk_univ] at hl
    exact (lt_irrefl _ hl)
  choose x hx using avoid
  refine ⟨x, ?_⟩
  intro i
  obtain ⟨⟨n, j⟩, rfl⟩ := hr i
  refine ⟨n, ?_⟩
  intro hm
  exact hx n (Set.mem_iUnion.mpr ⟨j, hm⟩)

end
end FRONTIER10C.BorelPartition
