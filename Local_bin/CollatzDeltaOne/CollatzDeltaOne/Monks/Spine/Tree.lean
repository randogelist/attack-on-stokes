import CollatzDeltaOne.Monks.Spine.Residues

namespace CollatzDeltaOne.Monks

open CollatzAP
open CollatzDensity (OrdinaryTerminates)

set_option autoImplicit false

def BadUnit (n : ℕ) : Prop :=
  0 < n ∧ n % 3 ≠ 0 ∧ ¬ OrdinaryTerminates n

noncomputable def badPrefix (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (X + 1)).filter BadUnit

theorem mem_badPrefix {X n : ℕ} : n ∈ badPrefix X ↔ n ≤ X ∧ BadUnit n := by
  classical
  simp only [badPrefix, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

private noncomputable def other (n : ℕ) : ℕ :=
  if h : 0 < n ∧ n % 3 ≠ 0 then
    Classical.choose (fork_preimage n h.1 h.2)
  else 0

private theorem other_spec {n : ℕ} (hn : BadUnit n) :
    0 < other n ∧ other n < 16*n ∧ other n % 3 ≠ 0 ∧ orbit 4 (other n) = n := by
  have h : 0 < n ∧ n % 3 ≠ 0 := ⟨hn.1, hn.2.1⟩
  rw [other, dif_pos h]
  exact Classical.choose_spec (fork_preimage n h.1 h.2)

private noncomputable def child (n a : ℕ) : ℕ :=
  if a = 0 then 16*n else other n

private theorem even_four (n : ℕ) : orbit 4 (16*n) = n := by
  change H (H (H (H (16*n)))) = n
  rw [show 16*n = 2*(2*(2*(2*n))) by omega, h_double, h_double, h_double, h_double]

private theorem child_spec {n : ℕ} (hn : BadUnit n) (a : ℕ) :
    child n a ≤ 16*n ∧ BadUnit (child n a) ∧ orbit 4 (child n a) = n := by
  have hs : 0 < child n a ∧ child n a ≤ 16*n ∧ child n a % 3 ≠ 0 ∧
      orbit 4 (child n a) = n := by
    by_cases ha : a = 0
    · simp only [child, if_pos ha]
      have hpos := hn.1
      have hmod := hn.2.1
      have hu : 16*n % 3 ≠ 0 := by
        rw [Nat.mul_mod, show 16 % 3 = 1 by decide, Nat.one_mul, Nat.mod_mod]
        exact hmod
      exact ⟨by omega, le_rfl, hu, even_four n⟩
    · simp only [child, if_neg ha]
      obtain ⟨hp, hl, hu, ho⟩ := other_spec hn
      exact ⟨hp, hl.le, hu, ho⟩
  obtain ⟨hp, hl, hu, ho⟩ := hs
  have hm : Meets (child n a) n := ⟨4, 0, ho⟩
  exact ⟨hl, ⟨hp, hu, fun ht => hn.2.2 ((same_outcome hm).mp ht)⟩, ho⟩

/-- Different parents cannot yield the same child, since four applications
of H recover the parent. The two children at one parent have different sizes. -/
theorem bad_branching (X : ℕ) :
    2 * (badPrefix X).card ≤ (badPrefix (16*X)).card := by
  have hcard : ((badPrefix X).product (Finset.range 2)).card ≤
      (badPrefix (16*X)).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => child p.1 p.2)
    · rintro ⟨n,a⟩ hp
      obtain ⟨hn, hu⟩ := mem_badPrefix.mp (Finset.mem_product.mp hp).1
      obtain ⟨hl, hb, _⟩ := child_spec hu a
      exact mem_badPrefix.mpr ⟨hl.trans (Nat.mul_le_mul_left 16 hn), hb⟩
    · rintro ⟨n,a⟩ hp ⟨m,b⟩ hq he
      change child n a = child m b at he
      obtain ⟨hn, ha⟩ := Finset.mem_product.mp hp
      obtain ⟨hm, hb⟩ := Finset.mem_product.mp hq
      have hn' : BadUnit n := (mem_badPrefix.mp hn).2
      have hm' : BadUnit m := (mem_badPrefix.mp hm).2
      have heq : n = m := calc
        n = orbit 4 (child n a) := (child_spec hn' a).2.2.symm
        _ = orbit 4 (child m b) := congrArg (orbit 4) he
        _ = m := (child_spec hm' b).2.2
      subst m
      have ha' : a < 2 := Finset.mem_range.mp ha
      have hb' : b < 2 := Finset.mem_range.mp hb
      have ho : other n < 16*n := (other_spec hn').2.1
      have hab : a = b := by
        unfold child at he
        split_ifs at he <;> omega
      subst b
      rfl
  simpa only [Finset.card_product, Finset.card_range, Nat.mul_comm] using hcard

theorem bad_tree {n : ℕ} (hn : BadUnit n) (r : ℕ) :
    2 ^ r ≤ (badPrefix (16 ^ r * n)).card := by
  induction r with
  | zero =>
    simp only [pow_zero, one_mul]
    exact Finset.card_pos.mpr ⟨n, mem_badPrefix.mpr ⟨le_rfl, hn⟩⟩
  | succ r ih =>
    rw [Nat.pow_succ' (m := 2) (n := r), Nat.pow_succ' (m := 16) (n := r), Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 2 ih).trans (bad_branching (16 ^ r * n))

end CollatzDeltaOne.Monks
