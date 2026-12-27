import Mathlib

/-! Partition the nonzero terms of a finite sequence into arithmetic progressions. -/

namespace OldroydBConcentration

open Finset
noncomputable section

private def active (N : ℕ) (x : ℕ → ℝ) : Finset ℕ :=
  (Icc 1 N).filter (fun i => x i ≠ 0)

private def heads (N n : ℕ) (x : ℕ → ℝ) : Finset ℕ :=
  (active N x).filter (fun a => a - n ∉ active N x)

/-- A zero step has length zero by convention. -/
private theorem exists_stop (N n : ℕ) (x : ℕ → ℝ) (a : ℕ) :
    ∃ k : ℕ, a + k * n ∉ active N x ∨ n = 0 := by
  by_cases hn : n = 0
  · exact ⟨0, Or.inr hn⟩
  have hn' : 1 ≤ n := by omega
  have h : N + 1 ≤ (N + 1) * n := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (N + 1) hn'
  refine ⟨N + 1, Or.inl ?_⟩
  intro hi
  have hle := (mem_Icc.mp (mem_filter.mp hi).1).2
  omega

private def runLen (N n : ℕ) (x : ℕ → ℝ) (a : ℕ) : ℕ :=
  Nat.find (exists_stop N n x a)

private def progression (N n : ℕ) (x : ℕ → ℝ) (a : ℕ) : Finset ℕ :=
  (range (runLen N n x a)).image (fun k => a + k * n)

/-- Maximal runs of nonzero entries in the cutoff interval, with step n. -/
def runs (N n : ℕ) (x : ℕ → ℝ) : Finset (Finset ℕ) :=
  (heads N n x).image (progression N n x)

private theorem before_stop {N n : ℕ} {x : ℕ → ℝ} {a k : ℕ}
    (hk : k < runLen N n x a) : a + k * n ∈ active N x := by
  by_contra h
  exact Nat.find_min (exists_stop N n x a) hk (Or.inl h)

private theorem at_stop {N n : ℕ} {x : ℕ → ℝ} (hn : 0 < n) (a : ℕ) :
    a + runLen N n x a * n ∉ active N x :=
  (Nat.find_spec (exists_stop N n x a)).resolve_right hn.ne'

private theorem len_pos {N n : ℕ} {x : ℕ → ℝ} {a : ℕ} (hn : 0 < n)
    (ha : a ∈ heads N n x) : 0 < runLen N n x a := by
  apply Nat.pos_of_ne_zero
  intro h
  have ht := at_stop (N := N) (x := x) hn a
  rw [h, Nat.zero_mul, Nat.add_zero] at ht
  exact ht (mem_filter.mp ha).1

private theorem cover {N n : ℕ} {x : ℕ → ℝ} (hn : 0 < n) (i : ℕ)
    (hi : i ∈ active N x) : ∃ J ∈ runs N n x, i ∈ J := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hp : i - n ∈ active N x
    · have hpos : 1 ≤ i - n := (mem_Icc.mp (mem_filter.mp hp).1).1
      obtain ⟨J, hJ, hprev⟩ := ih (i - n) (by omega) hp
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hJ
      obtain ⟨k, hk, he⟩ := mem_image.mp hprev
      have hk' : k < runLen N n x a := mem_range.mp hk
      have he' : a + (k + 1) * n = i := by
        rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, he]
        omega
      have hnext : k + 1 < runLen N n x a := by
        by_contra h
        have hlast : k + 1 = runLen N n x a := by omega
        rw [hlast] at he'
        exact at_stop (N := N) (x := x) hn a (he'.symm ▸ hi)
      exact ⟨progression N n x a, mem_image_of_mem _ ha,
        mem_image.mpr ⟨k + 1, mem_range.mpr hnext, he'⟩⟩
    · have ha : i ∈ heads N n x := mem_filter.mpr ⟨hi, hp⟩
      exact ⟨progression N n x i, mem_image_of_mem _ ha,
        mem_image.mpr ⟨0, mem_range.mpr (len_pos hn ha), by simp⟩⟩

/-- Two heads whose runs meet cannot occur at different positions. -/
private theorem head_le {N n : ℕ} {x : ℕ → ℝ} {a b i : ℕ}
    (ha : a ∈ heads N n x) (hi : i ∈ progression N n x a)
    (hj : i ∈ progression N n x b) : a ≤ b := by
  obtain ⟨k, _, hk⟩ := mem_image.mp hi
  obtain ⟨j, hj', he⟩ := mem_image.mp hj
  have hlen : j < runLen N n x b := mem_range.mp hj'
  by_contra h
  have hkj : k < j := by
    by_contra h'
    have hmul := Nat.mul_le_mul_right n (show j ≤ k by omega)
    omega
  have hprev : a - n = b + (j - (k + 1)) * n := by
    have hmul := Nat.mul_le_mul_right n (show k + 1 ≤ j from hkj)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [Nat.sub_mul, Nat.add_mul, Nat.one_mul]
    omega
  apply (mem_filter.mp ha).2
  rw [hprev]
  exact before_stop (by omega)

private theorem runs_disjoint (N n : ℕ) (x : ℕ → ℝ) :
    Set.PairwiseDisjoint (↑(runs N n x) : Set (Finset ℕ)) (fun J => J) := by
  intro J hJ L hL hne
  change J ∈ runs N n x at hJ
  change L ∈ runs N n x at hL
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hJ
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hL
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact hne (congrArg (progression N n x) (le_antisymm (head_le ha hi hj) (head_le hb hj hi)))

theorem sum_runs (N n : ℕ) (x f : ℕ → ℝ) (hn : 0 < n)
    (hz : ∀ i, x i = 0 → f i = 0) :
    (∑ J ∈ runs N n x, ∑ i ∈ J, f i) = ∑ i ∈ Icc 1 N, f i := by
  have hu : (runs N n x).biUnion (fun J => J) = active N x := by
    ext i
    rw [mem_biUnion]
    constructor
    · rintro ⟨J, hJ, hi⟩
      obtain ⟨a, _, rfl⟩ := mem_image.mp hJ
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
      exact before_stop (mem_range.mp hk)
    · exact cover hn i
  calc
    (∑ J ∈ runs N n x, ∑ i ∈ J, f i) =
        ∑ i ∈ (runs N n x).biUnion (fun J => J), f i :=
      (Finset.sum_biUnion (runs_disjoint N n x)).symm
    _ = ∑ i ∈ active N x, f i := by rw [hu]
    _ = ∑ i ∈ Icc 1 N, f i := by
      apply Finset.sum_subset (filter_subset _ _)
      intro i hi hi'
      apply hz
      by_contra h
      exact hi' (mem_filter.mpr ⟨hi, h⟩)

theorem run_spec (N n : ℕ) (x : ℕ → ℝ) (hn : 0 < n)
    (cut : ∀ i, N < i → x i = 0) {J : Finset ℕ} (hj : J ∈ runs N n x) :
    ∃ a l : ℕ, 0 < a ∧ 0 < l ∧ J = (range l).image (fun k => a + k*n) ∧
      (∀ k < l, x (a+k*n) ≠ 0) ∧ x (a+l*n) = 0 := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
  have ha' : 1 ≤ a := (mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
  refine ⟨a, runLen N n x a, ha', len_pos hn ha, rfl, ?_, ?_⟩
  · intro k hk
    exact (mem_filter.mp (before_stop hk)).2
  · by_cases ht : N < a + runLen N n x a * n
    · exact cut _ ht
    · by_contra h
      exact at_stop (N := N) (x := x) hn a
        (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, le_of_not_gt ht⟩, h⟩)

theorem run_sum (n a l : ℕ) (hn : 0 < n) (f : ℕ → ℝ) :
    (∑ i ∈ (range l).image (fun k => a + k*n), f i) = ∑ k ∈ range l, f (a+k*n) := by
  apply Finset.sum_image
  intro i _ j _ he
  exact mul_right_cancel₀ hn.ne' (Nat.add_left_cancel he)

end
end OldroydBConcentration
