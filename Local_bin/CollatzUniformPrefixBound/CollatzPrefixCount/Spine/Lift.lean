import CollatzReciprocalSummability20Bridge

set_option autoImplicit false

namespace ConditionalClosure.Reciprocal20

open CollatzAP

/-- Evaluate a predicate after exactly t shortcut steps. -/
def marked (t : ℕ) (p : ℕ → Prop) (n : ℕ) : Prop := p (orbit t n)

private theorem start_le_scaled_orbit (i n : ℕ) : n ≤ orbit i n * 2 ^ i := by
  induction i generalizing n with
  | zero =>
    change n ≤ n * 2 ^ 0
    simp
  | succ i ih =>
    have hs : n ≤ H n * 2 := by
      unfold H
      split_ifs <;> omega
    rw [orbit_succ_first, pow_succ, ← mul_assoc]
    exact hs.trans (Nat.mul_le_mul_right 2 (ih (H n)))

private theorem restore_tail {Y t n : ℕ} (hn : Y * 2 ^ t < n)
    (hm : marked t (OrbitTail Y) n) : OrbitTail Y n := by
  change OrbitTail Y (orbit t n) at hm
  refine ⟨lt_of_le_of_lt (Nat.zero_le _) hn, ?_⟩
  intro i
  by_cases hi : i ≤ t
  · apply lt_of_not_ge
    intro hy
    have hp : (2 : ℕ) ^ i ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) hi
    exact (not_le_of_gt hn) ((start_le_scaled_orbit i n).trans (Nat.mul_le_mul hy hp))
  · have hs : i - t + t = i := Nat.sub_add_cancel (by omega)
    have h := hm.2 (i - t)
    rw [← orbit_add, hs] at h
    exact h

/-- Replacing the original test by its later mark introduces at most Y * 2^t starts. -/
theorem marked_upper (Y t Z : ℕ) :
    prefixCount (marked t (OrbitTail Y)) Z ≤ prefixCount (OrbitTail Y) Z + Y * 2 ^ t := by
  classical
  let A := (Finset.Icc 1 Z).filter (marked t (OrbitTail Y))
  let B := (Finset.Icc 1 Z).filter (OrbitTail Y)
  let C := Finset.Icc 1 (Y * 2 ^ t)
  have hc : C.card = Y * 2 ^ t := by simp [C, Nat.card_Icc]
  have hs : A ⊆ B ∪ C := by
    intro n hn
    obtain ⟨hZ, hm⟩ := Finset.mem_filter.mp hn
    apply Finset.mem_union.mpr
    by_cases hsmall : n ≤ Y * 2 ^ t
    · exact Or.inr (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hZ).1, hsmall⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hZ, restore_tail (lt_of_not_ge hsmall) hm⟩)
  change A.card ≤ B.card + Y * 2 ^ t
  calc
    A.card ≤ (B ∪ C).card := Finset.card_le_card hs
    _ ≤ B.card + C.card := Finset.card_union_le B C
    _ = _ := by rw [hc]

private theorem count_mono_on_starts {p q : ℕ → Prop} (Z : ℕ)
    (h : ∀ n, p n → q n) : prefixCount p Z ≤ prefixCount q Z := by
  classical
  unfold prefixCount
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hZ,hp⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hZ,h n hp⟩

/-- Every tail survives the time shift, retaining the original starting residue. -/
theorem marked_residue (Y t Z : ℕ) :
    prefixCount (fun n => OrbitTail Y n ∧ n % 3 = 2) Z ≤
      prefixCount (fun n => marked t (OrbitTail Y) n ∧ n % 3 = 2) Z := by
  apply count_mono_on_starts
  rintro n ⟨ht,hr⟩
  refine ⟨?_,hr⟩
  change OrbitTail Y (orbit t n)
  refine ⟨lt_of_le_of_lt (Nat.zero_le Y) (ht.2 t), ?_⟩
  intro i
  rw [← orbit_add]
  exact ht.2 (i + t)

end ConditionalClosure.Reciprocal20
