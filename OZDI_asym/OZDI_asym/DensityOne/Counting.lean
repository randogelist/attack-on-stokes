import OZDI_asym.Density
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

/-!
# Counting simultaneous failures of moving tests

The shifts in a window are u + 1 through u + N. A block contains offsets,
not absolute shifts. Its capacity is the largest permitted number of failures.
An exclusion lemma for exactly capacity + 1 witnesses suffices. Blocks may
overlap and need not have equal lengths or capacities.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

def windowCount (bad : ℕ → Prop) (u N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter (fun j => bad (u + j + 1))).card

theorem windowCount_le (bad : ℕ → Prop) (u N : ℕ) :
    windowCount bad u N ≤ N := by
  classical
  unfold windowCount
  exact (Finset.card_filter_le _ _).trans (Finset.card_range N).le

theorem windowCount_mono (bad : ℕ → Prop) (u : ℕ) :
    Monotone (windowCount bad u) := by
  classical
  intro N M hNM
  unfold windowCount
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hr, hb⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hr) hNM), hb⟩

/-- The original fixed-family count is a special case. -/
theorem windowCount_fixed (S : Finset Test) (u N : ℕ) :
    windowCount (fun r => ¬ Clears S r) u N = failures S u N := by
  classical
  unfold windowCount failures
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_filter]

structure BlockLayout (u N budget : ℕ) where
  labels : Finset ℕ
  block : ℕ → Finset ℕ
  cap : ℕ → ℕ
  cover : ∀ j < N, ∃ i ∈ labels, j ∈ block i
  cost : (∑ i ∈ labels, cap i) ≤ budget

theorem BlockLayout.bound {bad : ℕ → Prop} {u N budget : ℕ}
    (h : BlockLayout u N budget)
    (hexclude : ∀ i ∈ h.labels, ∀ A : Finset ℕ, A ⊆ h.block i →
      A.card = h.cap i + 1 → (∀ j ∈ A, bad (u + j + 1)) → False) :
    windowCount bad u N ≤ budget := by
  classical
  let hits (i : ℕ) := (h.block i).filter (fun j => bad (u + j + 1))
  have local_bound (i : ℕ) (hi : i ∈ h.labels) : (hits i).card ≤ h.cap i := by
    by_contra hn
    have hmany : h.cap i + 1 ≤ (hits i).card := Nat.lt_of_not_ge hn
    obtain ⟨A, hA, hc⟩ := Finset.exists_subset_card_eq hmany
    exact hexclude i hi A
      (fun _ hj => (Finset.mem_filter.mp (hA hj)).1) hc
      (fun _ hj => (Finset.mem_filter.mp (hA hj)).2)
  have hsub : (Finset.range N).filter (fun j => bad (u + j + 1)) ⊆
      h.labels.biUnion hits := by
    intro j hj
    obtain ⟨hr, hb⟩ := Finset.mem_filter.mp hj
    obtain ⟨i, hi, hji⟩ := h.cover j (Finset.mem_range.mp hr)
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hji, hb⟩⟩
  calc
    windowCount bad u N ≤ (h.labels.biUnion hits).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ h.labels, (hits i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ h.labels, h.cap i := Finset.sum_le_sum local_bound
    _ ≤ budget := h.cost

/-- Blocks of at most T + 1 consecutive offsets. An empty last block is harmless. -/
def BlockLayout.consecutive (u N T cap : ℕ) :
    BlockLayout u N ((N / (T + 1) + 1) * cap) where
  labels := Finset.range (N / (T + 1) + 1)
  block := fun i => (Finset.range N).filter (fun j => j / (T + 1) = i)
  cap := fun _ => cap
  cover := by
    intro j hj
    refine ⟨j / (T + 1), Finset.mem_range.mpr ?_,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, rfl⟩⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hj.le)
  cost := by simp

/-- Match the K^m threshold in the integer-matrix argument, with arbitrary
positive threshold q. The witness shifts are contained in a block of diameter T. -/
theorem windowCount_consecutive {bad : ℕ → Prop} {u N T q : ℕ} (hq : 0 < q)
    (hexclude : ∀ a : ℕ, ∀ A : Finset ℕ, A.card = q →
      (∀ j ∈ A, j < N ∧ a ≤ j ∧ j ≤ a + T ∧ bad (u + j + 1)) → False) :
    windowCount bad u N ≤ (N / (T + 1) + 1) * (q - 1) := by
  apply (BlockLayout.consecutive u N T (q - 1)).bound
  intro i _ A hA hc hb
  change A.card = q - 1 + 1 at hc
  apply hexclude ((T + 1) * i) A (by omega)
  intro j hj
  have hm : j ∈ (Finset.range N).filter (fun j => j / (T + 1) = i) := hA hj
  obtain ⟨hr, he⟩ := Finset.mem_filter.mp hm
  have heq := Nat.div_add_mod j (T + 1)
  rw [he] at heq
  have hlt := Nat.mod_lt j (Nat.succ_pos T)
  exact ⟨Finset.mem_range.mp hr, by omega, by omega, hb j hj⟩

/-- Add two adjacent counting estimates, retaining the absolute origin. -/
theorem windowCount_append_le (bad : ℕ → Prop) (u N M : ℕ) :
    windowCount bad u (N + M) ≤ windowCount bad u N + windowCount bad (u + N) M := by
  classical
  let left := (Finset.range N).filter (fun j => bad (u + j + 1))
  let right := (Finset.range M).filter (fun j => bad (u + N + j + 1))
  have hsub : (Finset.range (N + M)).filter (fun j => bad (u + j + 1)) ⊆
      left ∪ right.image (fun i => N + i) := by
    intro j hj
    obtain ⟨hr, hb⟩ := Finset.mem_filter.mp hj
    have hjNM := Finset.mem_range.mp hr
    by_cases h : j < N
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hb⟩))
    · refine Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨j - N, ?_, by omega⟩))
      change j - N ∈ (Finset.range M).filter (fun j => bad (u + N + j + 1))
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      change bad (u + N + (j - N) + 1)
      rw [show u + N + (j - N) + 1 = u + j + 1 by omega]
      exact hb
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (Nat.le_refl _) Finset.card_image_le))

/-- Combine the shells [2^i, 2^(i+1)) from the first positive shift. -/
theorem windowCount_dyadic (bad : ℕ → Prop) (cost : ℕ → ℕ)
    (hshell : ∀ i : ℕ, windowCount bad (2 ^ i - 1) (2 ^ i) ≤ cost i) (d : ℕ) :
    windowCount bad 0 (2 ^ d - 1) ≤ ∑ i ∈ Finset.range d, cost i := by
  induction d with
  | zero => simp [windowCount]
  | succ d ih =>
    have hp : 0 < (2 : ℕ) ^ d := pow_pos (by decide) d
    have hs : (2 : ℕ) ^ (d + 1) - 1 = 2 ^ d - 1 + 2 ^ d := by
      rw [pow_succ]
      omega
    rw [hs, Finset.sum_range_succ]
    apply (windowCount_append_le bad 0 (2 ^ d - 1) (2 ^ d)).trans
    rw [Nat.zero_add]
    exact Nat.add_le_add ih (hshell d)

/-- Use the full cost of the last shell even if the prefix stops inside it. -/
theorem windowCount_prefix (bad : ℕ → Prop) (cost : ℕ → ℕ)
    (hshell : ∀ i : ℕ, windowCount bad (2 ^ i - 1) (2 ^ i) ≤ cost i)
    {N d : ℕ} (hN : N < 2 ^ d) :
    windowCount bad 0 N ≤ ∑ i ∈ Finset.range d, cost i :=
  (windowCount_mono bad 0 (show N ≤ 2 ^ d - 1 by omega)).trans
    (windowCount_dyadic bad cost hshell d)

end Secondgen.Admission.OZDIAsym.DensityOne

end
