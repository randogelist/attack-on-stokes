import FRONTIER10C.BorelPartition.Spine.Bounded

/-! First failures and large coordinate fibers. -/

namespace FRONTIER10C.BorelPartition

open TopologicalSpace

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! Coordinate slices of Borel sets without small partitions. -/
section
variable {I : Type} [TopologicalSpace I] [DiscreteTopology I]
variable {E : Set (ℕ → I)}

theorem bp_inter {D U : Set (ℕ → I)}
    (hd : BorelSet D) (hu : BorelSet U) : BorelSet (D ∩ U) := by
  letI : MeasurableSpace (ℕ → I) := borel (ℕ → I)
  change MeasurableSet D at hd
  change MeasurableSet U at hu
  exact hd.inter hu

private theorem bp_all (V : ℕ → Set (ℕ → I))
    (hv : ∀ n, BorelSet (V n)) : BorelSet (⋂ n, V n) := by
  letI : MeasurableSpace (ℕ → I) := borel (ℕ → I)
  change ∀ n, MeasurableSet (V n) at hv
  exact MeasurableSet.iInter hv

theorem bp_test (n : ℕ) (Q : I → Prop) :
    BorelSet {x : ℕ → I | Q (x n)} := by
  letI : MeasurableSpace (ℕ → I) := borel (ℕ → I)
  letI : BorelSpace (ℕ → I) := ⟨rfl⟩
  exact ((isOpen_discrete {a : I | Q a}).preimage
    (continuous_apply (A := fun _ : ℕ => I) n)).measurableSet

theorem bp_nat_le (hI : Cardinal.mk I = Cardinal.aleph Ordinal.omega0) :
    Cardinal.mk ℕ ≤ Cardinal.mk I := Cardinal.mk_nat.le.trans (bp_infinite hI)

theorem small_fibers {J : Type}
    (hI : Cardinal.mk I = Cardinal.aleph Ordinal.omega0)
    (hj : Cardinal.mk J ≤ Cardinal.mk I)
    (D : Set (ℕ → I)) (g : (ℕ → I) → J)
    (h : ∀ i, SmallPartition (D ∩ {x | g x = i})) : SmallPartition D := by
  let V (i : J) := D ∩ {x | g x = i}
  have hu : (⋃ i, V i) = D := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact hi.1
    · exact fun hx => Set.mem_iUnion.mpr ⟨g x, hx, rfl⟩
  rw [← hu]
  apply small_glue hI hj V h
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj'
  have he : g x = i := hi.2
  exact hij (he.symm.trans hj'.2)

/-- Partition the points failing some coordinate test by the first failure. -/
private theorem bp_peel (hI : Cardinal.mk I = Cardinal.aleph Ordinal.omega0)
    (hE : BorelSet E) (A : ℕ → Set I)
    (hc : SmallPartition (E ∩ ⋂ k, {x : ℕ → I | x k ∈ A k}))
    (hbad : ∀ k i, i ∉ A k → SmallPartition (E ∩ {x | x k = i})) :
    SmallPartition E := by
  classical
  let C := E ∩ ⋂ k, {x : ℕ → I | x k ∈ A k}
  let P (k : ℕ) := (E ∩ {x : ℕ → I | x k ∉ A k}) ∩
    ⋂ j, {x : ℕ → I | j < k → x j ∈ A j}
  have hp (k : ℕ) : SmallPartition (P k) := by
    have hpb : BorelSet (P k) :=
      bp_inter (bp_inter hE (bp_test k (fun a => a ∉ A k)))
        (bp_all (fun j => {x : ℕ → I | j < k → x j ∈ A j})
          (fun j => bp_test j (fun a => j < k → a ∈ A j)))
    apply small_fibers hI (J := I) le_rfl (P k) (fun x => x k)
    intro i
    have hi : BorelSet (P k ∩ {x | x k = i}) :=
      bp_inter hpb (bp_test k (fun a => a = i))
    by_cases ha : i ∈ A k
    · apply small_single hI hi
      refine ⟨∅, Set.countable_empty, ?_⟩
      intro x hx
      have he : x k = i := hx.2
      have hno : x k ∉ A k := hx.1.1.2
      rw [he] at hno
      exact False.elim (hno ha)
    · exact small_restrict (hbad k i ha) hi (fun _ hx => ⟨hx.1.1.1, hx.2⟩)
  have no_later (j k : ℕ) (hjk : j < k) : Disjoint (P j) (P k) := by
    apply Set.disjoint_left.mpr
    intro x hj hk
    have hno : x j ∉ A j := hj.1.2
    have hyes : j < k → x j ∈ A j := Set.mem_iInter.mp hk.2 j
    exact hno (hyes hjk)
  have hd (j k : ℕ) (hjk : j ≠ k) : Disjoint (P j) (P k) := by
    rcases lt_or_gt_of_ne hjk with h | h
    · exact no_later _ _ h
    · exact (no_later _ _ h).symm
  have hc' : Disjoint C (⋃ k, P k) := by
    apply Set.disjoint_left.mpr
    intro x hx hu
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hu
    have hno : x k ∉ A k := hk.1.2
    exact hno (Set.mem_iInter.mp hx.2 k)
  have he : C ∪ (⋃ k, P k) = E := by
    ext x
    constructor
    · rintro (hc₁ | hu)
      · exact hc₁.1
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hu
        exact hk.1.1
    · intro hx
      by_cases h : ∃ k, x k ∉ A k
      · right
        refine Set.mem_iUnion.mpr ⟨Nat.find h, ⟨hx, Nat.find_spec h⟩, ?_⟩
        apply Set.mem_iInter.mpr
        intro j hj
        exact not_not.mp (Nat.find_min h hj)
      · left
        refine ⟨hx, Set.mem_iInter.mpr ?_⟩
        intro k
        exact not_not.mp (fun hk => h ⟨k, hk⟩)
  rw [← he]
  exact small_two hI hc (small_glue hI (bp_nat_le hI) P hp hd) hc'

/-- Some coordinate has at least ℵ_n many non-small fibers, for every
finite n. There need not be a single coordinate working for every n. -/
theorem many_slices (hI : Cardinal.mk I = Cardinal.aleph Ordinal.omega0)
    (hE : BorelSet E) (hn : ¬ SmallPartition E) (n : ℕ) :
    ∃ k : ℕ, Cardinal.aleph (n : Ordinal.{0}) ≤
      Cardinal.mk ↥{i : I | ¬ SmallPartition (E ∩ {x | x k = i})} := by
  classical
  let A (k : ℕ) := {i : I | ¬ SmallPartition (E ∩ {x | x k = i})}
  by_contra h
  have hs (k : ℕ) : Cardinal.mk ↥(A k) ≤ Cardinal.aleph (n : Ordinal.{0}) :=
    (lt_of_not_ge (fun hk => h ⟨k, hk⟩)).le
  have hu : Cardinal.mk ↥(⋃ k, A k) < Cardinal.mk I := by
    calc
      _ ≤ Cardinal.sum (fun k => Cardinal.mk ↥(A k)) :=
        Cardinal.mk_iUnion_le_sum_mk (f := A)
      _ ≤ Cardinal.sum (fun _ : ℕ => Cardinal.aleph (n : Ordinal.{0})) :=
        Cardinal.sum_le_sum _ _ hs
      _ = Cardinal.mk ℕ * Cardinal.aleph (n : Ordinal.{0}) := Cardinal.sum_const' _ _
      _ = Cardinal.aleph (n : Ordinal.{0}) := by
        rw [Cardinal.mk_nat, Cardinal.aleph0_mul_aleph]
      _ < Cardinal.mk I := by
        rw [hI]
        exact Cardinal.aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 n)
  apply hn
  apply bp_peel hI hE A
  · have hb := bp_inter hE (bp_all (fun k => {x : ℕ → I | x k ∈ A k})
      (fun k => bp_test k (fun a => a ∈ A k)))
    apply small_bounded hI hb (⋃ k, A k) hu
    exact fun x hx k => Set.mem_iUnion.mpr ⟨k, Set.mem_iInter.mp hx.2 k⟩
  · intro k i hi
    change ¬ ¬ SmallPartition (E ∩ {x | x k = i}) at hi
    exact not_not.mp hi

end

end
end FRONTIER10C.BorelPartition
