import FRONTIER10C.BorelCH.Spine.Bounds

namespace FRONTIER10C.BorelCH

set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {I : Type}

/-- At digit n, the forbidden letters depend only on the first n letters. -/
def Rule (B : ℕ → W I → Set I) : Prop :=
  (∀ n x, Thin (B n x)) ∧
  ∀ n x y, (∀ k : ℕ, k < n → x k = y k) → B n x = B n y

/-- A single rule catches each word in A at some digit at or after n. -/
def Captured (n : ℕ) (A : Set (W I)) : Prop :=
  ∃ B : ℕ → W I → Set I, Rule B ∧
    ∀ x ∈ A, ∃ k : ℕ, n ≤ k ∧ x k ∈ B k x

theorem captured_cover {J : Type} (hJ : Cardinal.mk J ≤ Cardinal.aleph 1)
    {n : ℕ} {A : Set (W I)} (U : J → Set (W I))
    (hU : ∀ j, Captured n (U j)) (hc : ∀ x ∈ A, ∃ j, x ∈ U j) :
    Captured n A := by
  classical
  unfold Captured at hU
  choose B hB hh using hU
  refine ⟨fun k x => ⋃ j, B j k x, ⟨?_, ?_⟩, ?_⟩
  · intro k x
    exact thin_union hJ (fun j => B j k x) (fun j => (hB j).1 k x)
  · intro k x y hxy
    exact congrArg (fun V : J → Set I => ⋃ j, V j)
      (funext fun j => (hB j).2 k x y hxy)
  · intro x hx
    obtain ⟨j, hj⟩ := hc x hx
    obtain ⟨k, hk, ha⟩ := hh j x hj
    exact ⟨k, hk, Set.mem_iUnion.mpr ⟨j, ha⟩⟩

/-- Diagonalize by completing each finite prefix with arbitrary future letters. -/
theorem univ_not_captured (hI : Cardinal.mk I = Cardinal.aleph 2) :
    ¬ Captured 0 (Set.univ : Set (W I)) := by
  classical
  rintro ⟨B, hB, hh⟩
  have he (n : ℕ) (x : W I) : ∃ a : I, a ∉ B n x :=
    outside_thin hI (hB.1 n x)
  choose f hf using he
  obtain ⟨a, _⟩ := outside_thin hI (s := ∅) (by simp [Thin])
  let u : ℕ → W I :=
    Nat.rec (motive := fun _ => W I) (fun _ => a)
      (fun n y k => if k = n then f n y else y k)
  let x : W I := fun n => f n (u n)
  have past (n : ℕ) : ∀ k : ℕ, k < n → x k = u n k := by
    induction n with
    | zero => exact fun k hk => (Nat.not_lt_zero k hk).elim
    | succ n ih =>
      intro k hk
      change x k = (if k = n then f n (u n) else u n k)
      by_cases h : k = n
      · subst k
        simp only [x, if_pos (Eq.refl n)]
      · rw [if_neg h]
        exact ih k (by omega)
  obtain ⟨k, _, hk⟩ := hh x (Set.mem_univ _)
  rw [hB.2 k x (u k) (past k)] at hk
  exact hf k (u k) hk

/-- A cover of an uncaptured set has an uncaptured member.
No regularity or disjointness of the pieces is needed here. -/
theorem free_member {J : Type} (hJ : Cardinal.mk J ≤ Cardinal.aleph 1)
    {n : ℕ} {A : Set (W I)} (hA : ¬ Captured n A)
    (U : J → Set (W I)) (hc : ∀ x ∈ A, ∃ j, x ∈ U j) :
    ∃ j, ¬ Captured n (U j) := by
  classical
  by_contra h
  apply hA
  refine captured_cover hJ U ?_ hc
  intro j
  exact Classical.byContradiction fun hj => h ⟨j, hj⟩

theorem free_witness_digit {n : ℕ} {A : Set (W I)}
    (hA : ¬ Captured n A) (v : W I → ℕ) :
    ∃ j : ℕ, ¬ Captured n {x | x ∈ A ∧ v x = j} :=
  free_member nat_le_one hA (fun j => {x | x ∈ A ∧ v x = j})
    (fun x hx => ⟨v x, hx, rfl⟩)

def digitSlice (n : ℕ) (A : Set (W I)) (a : I) : Set (W I) :=
  {x | x ∈ A ∧ x n = a}

/-- If too few successors survived, forbid them now. On all other successors
use the corresponding rule from the next digit onwards. -/
theorem large_next {n : ℕ} {A : Set (W I)} (hA : ¬ Captured n A) :
    ¬ Thin {a : I | ¬ Captured (n + 1) (digitSlice n A a)} := by
  classical
  let S := {a : I | ¬ Captured (n + 1) (digitSlice n A a)}
  intro hS
  have aux (a : I) : ∃ B : ℕ → W I → Set I, Rule B ∧
      (a ∉ S → ∀ x ∈ digitSlice n A a, ∃ k : ℕ, n + 1 ≤ k ∧ x k ∈ B k x) := by
    by_cases ha : a ∈ S
    · exact ⟨fun _ _ => S, ⟨fun _ _ => hS, fun _ _ _ _ => rfl⟩,
        fun h => (h ha).elim⟩
    · have hcap : Captured (n + 1) (digitSlice n A a) :=
        Classical.byContradiction fun h => ha h
      obtain ⟨B, hB, hh⟩ := hcap
      exact ⟨B, hB, fun _ => hh⟩
  choose B hB hh using aux
  let D : ℕ → W I → Set I := fun k x => if n < k then B (x n) k x else S
  refine hA ⟨D, ⟨?_, ?_⟩, ?_⟩
  · intro k x
    by_cases hk : n < k
    · simp only [D, if_pos hk]
      exact (hB (x n)).1 k x
    · simp only [D, if_neg hk]
      exact hS
  · intro k x y hxy
    by_cases hk : n < k
    · simp only [D, if_pos hk]
      rw [hxy n hk]
      exact (hB (y n)).2 k x y hxy
    · simp only [D, if_neg hk]
  · intro x hx
    by_cases ha : x n ∈ S
    · exact ⟨n, le_rfl, by simpa only [D, if_neg (Nat.lt_irrefl n)] using ha⟩
    · obtain ⟨k, hk, hmem⟩ := hh (x n) ha x ⟨hx, rfl⟩
      have hnk : n < k := hk
      exact ⟨k, Nat.le_of_lt hnk, by simpa only [D, if_pos hnk] using hmem⟩

theorem free_nonempty {n : ℕ} {A : Set (W I)} (hA : ¬ Captured n A) :
    A.Nonempty := by
  classical
  by_contra h
  have ht : Thin (∅ : Set I) := by simp [Thin]
  exact hA ⟨fun _ _ => ∅, ⟨fun _ _ => ht, fun _ _ _ _ => rfl⟩,
    fun x hx => (h ⟨x, hx⟩).elim⟩

end FRONTIER10C.BorelCH
