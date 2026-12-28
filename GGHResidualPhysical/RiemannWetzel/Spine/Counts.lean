import RiemannWetzel.Spine.Products

/-!
BX05. Half-open intervals and ties in the table.
At most the last visible occurrence can be deleted from a prefix.
-/
noncomputable section
namespace RiemannWetzel.Spectrum
open Filter Set
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {D : Spectrum} {b c : Config} {U : Set ℝ}

theorem allowed_box (h : D.allowed U b) : D.Box b := by
  classical
  intro i
  have hi := h i
  unfold canMove at hi
  split_ifs at hi
  · exact ⟨hi.1.le, hi.2.1.le, fun _ => hi.2.2.1⟩
  · rw [hi]
    exact D.base_box i

theorem allowed_support (h : D.allowed U b) {i : ℕ} (hm : D.a i < b i) :
    Ico (D.g i) (Real.sqrt (b i)) ⊆ U := by
  classical
  have hi := h i
  unfold canMove at hi
  split_ifs at hi
  · obtain ⟨y, hy, hU⟩ := hi.2.2.2
    exact fun _ ht => hU ⟨ht.1, ht.2.trans hy⟩
  · exact (hm.ne hi.symm).elim

theorem next_bound (hb : D.Box b) (i : ℕ) : b i ≤ D.a (i+1) := by
  rcases (hb i).1.eq_or_lt with he | hl
  · rw [← he]
    exact D.mono (Nat.le_succ i)
  · exact ((hb i).2.2 hl).le

theorem past (hb : D.Box b) {T : ℝ} {i : ℕ} (hi : D.g i ≤ T) :
    prefixCount b T i = i := by
  classical
  have hall (j : ℕ) (hj : j ∈ Finset.range i) : b j ≤ T^2 :=
    (next_bound hb j).trans ((D.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).trans
      (pow_le_pow_left₀ (D.positive i).le hi 2))
  unfold prefixCount
  calc
    _ = ∑ _j ∈ Finset.range i, (1 : ℕ) := Finset.sum_congr rfl fun j hj => if_pos (hall j hj)
    _ = i := by simp

theorem gap_count (hb : D.Box b) {T : ℝ} {i : ℕ} {f : Fn} (hf : D.Reads f b)
    (hi : D.g i ≤ T) (hu : T < D.g (i+1)) :
    count f T = i + if b i ≤ T^2 then 1 else 0 := by
  rw [hf T (i+1) ((D.positive i).trans_le hi) hu]
  have he := past hb hi
  unfold prefixCount at he ⊢
  rw [Finset.sum_range_succ, he]

theorem cutoff (D : Spectrum) (T : ℝ) :
    T < D.g 0 ∨ ∃ i, D.g i ≤ T ∧ T < D.g (i+1) := by
  by_cases h : T < D.g 0
  · exact Or.inl h
  right
  have hex : ∃ n : ℕ, T < D.g (n+1) := by
    obtain ⟨n, hn⟩ := (D.escapes.eventually (eventually_gt_atTop T)).exists
    exact ⟨n, hn.trans_le (D.sorted (Nat.le_succ n))⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases hidx : Nat.find hex with
  | zero => exact le_of_not_gt h
  | succ k =>
    have hk : k < Nat.find hex := by omega
    exact le_of_not_gt (Nat.find_min hex hk)

/-- The pair of inequalities avoids truncated subtraction. -/
theorem bx05 (hid : D.Identifies) (hb : D.Box b) (hr : D.Reads (D.curve b) b) :
    Discrepancy (D.curve b) := by
  intro T ht
  rcases D.cutoff T with h | ⟨i, hi, hu⟩
  · rw [hr T 0 ht h, hid.counts T 0 ht h]
    simp [prefixCount]
  · have hh : D.a i ≤ T^2 := pow_le_pow_left₀ (D.positive i).le hi 2
    rw [gap_count hb hr hi hu, gap_count D.base_box hid.counts hi hu, if_pos hh]
    split <;> omega

theorem confined_counts (hid : D.Identifies) (hb : D.allowed U b)
    (hr : D.Reads (D.curve b) b) {T : ℝ} (ht : 0 < T) (hout : T ∉ U) :
    count (D.curve b) T = count xi T := by
  rcases D.cutoff T with h | ⟨i, hi, hu⟩
  · rw [hr T 0 ht h, hid.counts T 0 ht h]
    simp [prefixCount]
  · have hh : D.a i ≤ T^2 := pow_le_pow_left₀ (D.positive i).le hi 2
    have hc : b i ≤ T^2 := by
      by_contra! hlt
      exact hout (allowed_support hb (hh.trans_lt hlt)
        ⟨hi, (Real.lt_sqrt ht.le).mpr hlt⟩)
    rw [gap_count (allowed_box hb) hr hi hu, gap_count D.base_box hid.counts hi hu,
      if_pos hh, if_pos hc]

theorem ref_counts (hid : D.Identifies) (hr : D.Reads D.ref D.a)
    (T : ℝ) (ht : 0 < T) : count D.ref T = count xi T := by
  obtain ⟨k, hk⟩ := (D.escapes.eventually (eventually_gt_atTop T)).exists
  rw [hr T k ht hk, hid.counts T k ht hk]

end RiemannWetzel.Spectrum
end
