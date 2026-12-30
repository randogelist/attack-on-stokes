import CollatzDeltaOne.Positive.Trimmed.PrefixScan
import CollatzDeltaOne.Positive.Trimmed.Prefix.Spine.Counts
import CollatzDeltaOne.Positive.Trimmed.Prefix.Spine.Exact

/-!
Test every nonempty prefix up to X at the same finite orbit time T.
Both the time bound and the prefix bound are inclusive.
-/
namespace CollatzDeltaOne.Positive.Trimmed.PrefixSchedule
open Finset
set_option autoImplicit false

def check (c X T : ℕ) : Bool :=
  Prefix.check c X T

theorem check_iff (c X T : ℕ) :
    check c X T = true ↔
      ∀ Y : ℕ, 0 < Y → Y ≤ X → Y < c * (witnessed Y T).card :=
  Prefix.check_iff c X T

theorem initial_hit {Y : ℕ} (hy : 0 < Y) (T : ℕ) :
    0 < (witnessed Y T).card := by
  exact card_pos.mpr ⟨1, (mem_witnessed Y T 1).mpr
    ⟨mem_Icc.mpr ⟨le_rfl,hy⟩, 0, mem_range.mpr (Nat.succ_pos T), rfl⟩⟩

theorem check_mono {c X Y S T : ℕ} (hYX : Y ≤ X) (hST : S ≤ T)
    (h : check c X S = true) : check c Y T = true := by
  exact Prefix.time_mono hST (Prefix.restrict_check hYX h)

theorem check_of_exact {c X T : ℕ} (hc : Counts c)
    (ht : witnessed X T = Inverse.hits X) : check c X T = true := by
  apply (check_iff c X T).mpr
  intro Y hy hYX
  rw [restrict_exact hYX ht, hits_count]
  exact hc Y hy

/-- At time zero, 1 suffices for the strict test through 2 with c = 3.
The start 2 itself first reaches 1 one step later. -/
theorem passing_before_exact :
    check 3 2 0 = true ∧ witnessed 2 0 ≠ Inverse.hits 2 := by
  constructor
  · decide
  · intro he
    have hh : 2 ∈ Inverse.hits 2 :=
      (mem_hits 2 2).mpr ⟨le_rfl, by decide, 1, rfl⟩
    rw [← he] at hh
    obtain ⟨_,k,hk,h⟩ := (mem_witnessed 2 0 2).mp hh
    have hlt := mem_range.mp hk
    have hz : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt)
    subst k
    exact (by decide : (2 : ℕ) ≠ 1) h

theorem counts_iff_check (c : ℕ) :
    Counts c ↔ ∀ X : ℕ, ∃ T : ℕ, check c X T = true := by
  constructor
  · intro hc X
    obtain ⟨T,ht⟩ := witnessed_eq X
    exact ⟨T,check_of_exact hc ht⟩
  · intro h X hx
    obtain ⟨S,hs⟩ := h X
    have hh := (check_iff c X S).mp hs X hx le_rfl
    rw [← hits_count]
    exact hh.trans_le (Nat.mul_le_mul_left c (card_le_card (witnessed_sub X S)))

/-- The equivalence only needs the original density limit. -/
theorem positive_iff_checks :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔
      ∃ c : ℕ, 0 < c ∧ ∀ X : ℕ, ∃ T : ℕ, check c X T = true := by
  rw [positive_iff_counts]
  exact exists_congr fun c => and_congr_right fun _ => counts_iff_check c

#print axioms positive_iff_checks
#print axioms passing_before_exact
end CollatzDeltaOne.Positive.Trimmed.PrefixSchedule
