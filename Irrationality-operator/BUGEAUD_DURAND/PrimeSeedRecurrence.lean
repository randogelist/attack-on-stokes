import BUGEAUD_DURAND.PrimeHitSeed
import Mathlib.Tactic.FieldSimp

/-! Prime-only transport of the existing verified SeedRecurrence donor.
The selected hit law is restricted to prime denominators; no quantitative
prime occupancy premise is asserted here.

 Exact recurrence for independent product-seed probabilities.
This is source-only prelean. It attaches the seed measure to the finite
normalized hit flow, without assuming independent successive parents. -/

namespace BugeaudDurand.PrimeSeedRecurrence

open Set MeasureTheory
open scoped BigOperators ENNReal
open BugeaudDurand.Prefix BugeaudDurand.Seed BugeaudDurand.PrimeHitSeed

open BugeaudDurand.PrimeHitSandwich

noncomputable section

variable {depth : ℕ → ℕ} (T : Plan depth)

def parentWord {k : ℕ} (v : Word (depth (k+1))) : Word (depth k) :=
  restrictWord (T.mono (Nat.le_succ k)) v

theorem BD_index_old {k : ℕ} (v : Word (depth (k+1))) (i : Fin k) :
    prescribedIndex T v i.castSucc = prescribedIndex T (parentWord T v) i := by
  unfold prescribedIndex parentWord
  apply congrArg (Sigma.mk i.val)
  exact (BD_restrict_comp (T.mono i.isLt.le) (T.mono (Nat.le_succ k)) v).symm

theorem BD_index_last {k : ℕ} (v : Word (depth (k+1))) :
    prescribedIndex T v (Fin.last k) = ⟨k,parentWord T v⟩ := rfl

theorem BD_coordinates_succ {k : ℕ} (v : Word (depth (k+1))) :
    seedCoordinates T v =
      insert ⟨k,parentWord T v⟩ (seedCoordinates T (parentWord T v)) := by
  classical
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp
      (show i ∈ (Finset.univ : Finset (Fin (k+1))).image (prescribedIndex T v) from hi)
    by_cases hlast : j.val = k
    · have he : j = Fin.last k := Fin.ext hlast
      rw [he, BD_index_last]
      exact Finset.mem_insert_self _ _
    · have hlt : j.val < k := by omega
      let j' : Fin k := ⟨j.val,hlt⟩
      have he : j = j'.castSucc := Fin.ext rfl
      rw [he, BD_index_old]
      exact Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ j'))
  · intro hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [← BD_index_last T v]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp
        (show i ∈ (Finset.univ : Finset (Fin k)).image
          (prescribedIndex T (parentWord T v)) from hi)
      rw [← BD_index_old T v j]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem BD_coordinate_fresh {k : ℕ} (v : Word (depth (k+1))) :
    (⟨k,parentWord T v⟩ : SeedIndex depth) ∉ seedCoordinates T (parentWord T v) := by
  classical
  intro hi
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp
    (show (⟨k,parentWord T v⟩ : SeedIndex depth) ∈
      (Finset.univ : Finset (Fin k)).image (prescribedIndex T (parentWord T v)) from hi)
  have he' : j.val = k := congrArg Sigma.fst he
  omega

theorem BD_old_coordinate_lt {k : ℕ} (v : Word (depth (k+1)))
    (i : SeedIndex depth) (hi : i ∈ seedCoordinates T (parentWord T v)) :
    i.1 < k := by
  classical
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp
    (show i ∈ (Finset.univ : Finset (Fin k)).image
      (prescribedIndex T (parentWord T v)) from hi)
  exact j.isLt

theorem BD_old_selection {k : ℕ} (v : Word (depth (k+1)))
    (i : SeedIndex depth) (hi : i.1 < k) :
    selectionPredicate T v i = selectionPredicate T (parentWord T v) i := by
  have hi' : i.1 < k+1 := Nat.lt_succ_of_lt hi
  simp only [selectionPredicate, dif_pos hi, dif_pos hi']
  have he :
      restrictWord (T.mono (Nat.succ_le_of_lt hi')) v =
        restrictWord (T.mono (Nat.succ_le_of_lt hi)) (parentWord T v) :=
    (BD_restrict_comp (T.mono (Nat.succ_le_of_lt hi)) (T.mono (Nat.le_succ k)) v).symm
  rw [he]

theorem BD_old_selection_count {k : ℕ} (v : Word (depth (k+1)))
    (i : SeedIndex depth) (hi : i.1 < k) :
    selectionCount T v i = selectionCount T (parentWord T v) i := by
  classical
  unfold selectionCount
  rw [BD_old_selection T v i hi]

theorem BD_new_selection {k : ℕ} (v : Word (depth (k+1))) :
    selectionPredicate T v ⟨k,parentWord T v⟩ =
      {r | T.select k (parentWord T v) r = v} := by
  simp only [selectionPredicate, dif_pos (Nat.lt_succ_self k), BD_restrict_self]

theorem BD_new_selection_count {k : ℕ} (v : Word (depth (k+1))) :
    selectionCount T v ⟨k,parentWord T v⟩ =
      Fintype.card {r : Fin (T.choices k (parentWord T v)) //
        T.select k (parentWord T v) r = v} := by
  classical
  simp [selectionCount, BD_new_selection, Fintype.card_subtype]

/-- Multiplication by the one new coordinate event is exact: previous
selection factors never change when extending the prescribed path. -/
theorem BD_seed_path_step {k : ℕ} (v : Word (depth (k+1)))
    (hroot : restrictWord (T.mono (Nat.zero_le (k+1))) v = T.root) :
    seedMeasure T {u | path T u (k+1) = v} =
      seedMeasure T {u | path T u k = parentWord T v} *
        ((selectionCount T v ⟨k,parentWord T v⟩ : ENNReal) /
          (T.choices k (parentWord T v) : ENNReal)) := by
  classical
  have hroot' :
      restrictWord (T.mono (Nat.zero_le k)) (parentWord T v) = T.root := by
    unfold parentWord
    rw [BD_restrict_comp]
    exact hroot
  rw [BD_seed_path_mass T v hroot, BD_seed_path_mass T (parentWord T v) hroot',
    BD_coordinates_succ T v, Finset.prod_insert (BD_coordinate_fresh T v)]
  have he :
      (∏ i ∈ seedCoordinates T (parentWord T v),
        (selectionCount T v i : ENNReal) / (T.choices i.1 i.2 : ENNReal)) =
      (∏ i ∈ seedCoordinates T (parentWord T v),
        (selectionCount T (parentWord T v) i : ENNReal) / (T.choices i.1 i.2 : ENNReal)) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [BD_old_selection_count T v i (BD_old_coordinate_lt T v i hi)]
  rw [he, mul_comm]

/-- Actual probability on a fixed stage word. -/
def stageProbability (S : HitSchedule) (j : ℕ) (w : Word (S.depth j)) : ENNReal :=
  seedMeasure (hitPlan S) {u | path (hitPlan S) u j = w}

def stageMass (S : HitSchedule) (j : ℕ) (w : Word (S.depth j)) : ℝ :=
  (stageProbability S j w).toReal

theorem BD_actual_probability_step (S : HitSchedule) (j : ℕ)
    (v : Word (S.depth (j+1))) :
    stageProbability S (j+1) v =
      stageProbability S j (restrictWord (stepLE S j) v) *
        ((primeHitMultiplicity (S.shell j) S.c v : ENNReal) /
          (prefixMass (stepLE S j) (primeHitMultiplicity (S.shell j) S.c)
            (restrictWord (stepLE S j) v) : ENNReal)) := by
  classical
  unfold stageProbability
  rw [BD_seed_path_step (hitPlan S) v (BD_root_compatible S v),
    BD_new_selection_count]
  have hv : v ∈ extensions (stepLE S j) (restrictWord (stepLE S j) v) :=
    (BD_mem_extensions (stepLE S j) _ _).mpr rfl
  change _ * ((Fintype.card {i : Fin ((hitPlan S).choices j
      (restrictWord (stepLE S j) v)) //
      (hitPlan S).select j (restrictWord (stepLE S j) v) i = v} : ENNReal) /
      ((hits S j (restrictWord (stepLE S j) v)).card : ENNReal)) = _
  rw [BD_selected_fiber_card S j _ v hv]
  unfold hits
  rw [BD_childHits_card]
  rfl

/-- The probability recurrence is the exact normalized finite flow
used by the collision identities. -/
theorem BD_stageMass_lift (S : HitSchedule) (j : ℕ)
    (v : Word (S.depth (j+1))) :
    stageMass S (j+1) v =
      BugeaudDurand.Flow.liftedMass (stepLE S j)
        (primeHitMultiplicity (S.shell j) S.c) (stageMass S j) v := by
  unfold stageMass BugeaudDurand.Flow.liftedMass
  rw [BD_actual_probability_step, ENNReal.toReal_mul, ENNReal.toReal_div]
  simp [mul_div_assoc]

#print axioms BD_coordinates_succ
#print axioms BD_coordinate_fresh
#print axioms BD_old_selection_count
#print axioms BD_seed_path_step
#print axioms BD_actual_probability_step
#print axioms BD_stageMass_lift

end
end BugeaudDurand.PrimeSeedRecurrence
