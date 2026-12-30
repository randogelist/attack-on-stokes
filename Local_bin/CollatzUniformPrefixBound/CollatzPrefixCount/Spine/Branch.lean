import CollatzReciprocalSummability20Bridge

set_option autoImplicit false
noncomputable section

namespace ConditionalClosure.Reciprocal20

/-- Only residue 2 modulo 3 can be the image of an odd start. -/
def oddImageCount (Y Z : ℕ) : ℕ :=
  prefixCount (fun n => OrbitTail Y n ∧ n % 3 = 2) Z

/-- All starts below X have images below the indicated cutoffs.
The endpoint X itself accounts for at most one extra start. -/
theorem branch_count_le (Y X A B : ℕ) (hA : X / 2 ≤ A) (hB : 3 * X / 2 ≤ B) :
    prefixCount (OrbitTail Y) X ≤
      prefixCount (OrbitTail Y) A + oddImageCount Y B + 1 := by
  classical
  let members := fun (p : ℕ → Prop) (N : ℕ) => (Finset.Icc 1 N).filter p
  have mem (p : ℕ → Prop) (N n : ℕ) :
      n ∈ members p N ↔ (1 ≤ n ∧ n ≤ N) ∧ p n := by
    dsimp only [members]
    rw [Finset.mem_filter, Finset.mem_Icc]
  let S := members (OrbitTail Y) X
  let E := members (OrbitTail Y) A
  let O := members (fun m => OrbitTail Y m ∧ m % 3 = 2) B
  let U := E.image (fun m => 2 * m)
  let V := O.image (fun m => (2 * m - 1) / 3)
  have cover : S ⊆ (U ∪ V) ∪ ({X} : Finset ℕ) := by
    intro n hn
    obtain ⟨⟨hn1, hnX⟩, ht⟩ := (mem (OrbitTail Y) X n).mp hn
    by_cases he : n = X
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr he))
    have hnext : OrbitTail Y (CollatzAP.H n) := by
      constructor
      · unfold CollatzAP.H
        split_ifs <;> omega
      · intro k
        rw [← CollatzAP.orbit_succ_first k n]
        exact ht.2 (k + 1)
    refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr ?_))
    by_cases hp : n % 2 = 0
    · have hstep : CollatzAP.H n = n / 2 := by simp [CollatzAP.H, hp]
      rw [hstep] at hnext
      have hm : n / 2 ∈ E :=
        (mem (OrbitTail Y) A (n / 2)).mpr ⟨⟨by omega, by omega⟩, hnext⟩
      exact Or.inl (Finset.mem_image.mpr ⟨n / 2, hm, by omega⟩)
    · have hstep : CollatzAP.H n = (3 * n + 1) / 2 := by simp [CollatzAP.H, hp]
      rw [hstep] at hnext
      have hm : (3 * n + 1) / 2 ∈ O := by
        apply (mem (fun m => OrbitTail Y m ∧ m % 3 = 2) B ((3 * n + 1) / 2)).mpr
        exact ⟨⟨by omega, by omega⟩, hnext, by omega⟩
      exact Or.inr (Finset.mem_image.mpr ⟨(3 * n + 1) / 2, hm, by omega⟩)
  have hU : U.card ≤ E.card := Finset.card_image_le
  have hV : V.card ≤ O.card := Finset.card_image_le
  change S.card ≤ E.card + O.card + 1
  calc
    S.card ≤ ((U ∪ V) ∪ ({X} : Finset ℕ)).card := Finset.card_le_card cover
    _ ≤ (U ∪ V).card + ({X} : Finset ℕ).card := Finset.card_union_le _ _
    _ ≤ E.card + O.card + 1 := by
      rw [Finset.card_singleton]
      exact add_le_add ((Finset.card_union_le U V).trans (add_le_add hU hV)) le_rfl

theorem branch_count (Y X : ℕ) :
    prefixCount (OrbitTail Y) X ≤
      prefixCount (OrbitTail Y) (X / 2) + oddImageCount Y (3 * X / 2) + 1 :=
  branch_count_le Y X _ _ le_rfl le_rfl

theorem branch_real (Y : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    prefixCount (OrbitTail Y) ⌊x⌋₊ ≤
      prefixCount (OrbitTail Y) ⌊x / 2⌋₊ + oddImageCount Y ⌊3 * x / 2⌋₊ + 1 := by
  have half (n : ℕ) (u : ℝ) (hu : (n : ℝ) ≤ u) : n / 2 ≤ ⌊u / 2⌋₊ := by
    apply Nat.le_floor
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have hd : ((n / 2 : ℕ) : ℝ) * 2 ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n 2
    exact hd.trans hu
  apply branch_count_le
  · exact half _ _ (Nat.floor_le hx)
  · apply half (3 * ⌊x⌋₊) (3 * x)
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hx) (by norm_num)

end ConditionalClosure.Reciprocal20
end
