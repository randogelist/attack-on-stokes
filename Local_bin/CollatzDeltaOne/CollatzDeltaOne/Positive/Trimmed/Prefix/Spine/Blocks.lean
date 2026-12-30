import CollatzDeltaOne.Positive.Trimmed.Prefix.Spine.Test

/-!
For c > 0 the strict count has to exceed Y / c, with natural division.
This quotient changes only at multiples of c. Test the left endpoint
of each quotient interval by scanning disjoint blocks of c starts.
-/
namespace CollatzDeltaOne.Positive.Trimmed.PrefixSchedule
open Finset
set_option autoImplicit false

theorem restrict_witnessed {Y X : ℕ} (h : Y ≤ X) (T : ℕ) :
    (witnessed X T).filter (fun n => n ≤ Y) = witnessed Y T := by
  ext n
  rw [mem_filter, mem_witnessed X T n, mem_witnessed Y T n,
    mem_Icc, mem_Icc]
  constructor
  · rintro ⟨⟨⟨hp,_⟩,ht⟩,hu⟩
    exact ⟨⟨hp,hu⟩,ht⟩
  · rintro ⟨⟨hp,hu⟩,ht⟩
    exact ⟨⟨⟨hp,hu.trans h⟩,ht⟩,hu⟩

private theorem prefix_mono {Y X : ℕ} (h : Y ≤ X) (T : ℕ) :
    (witnessed Y T).card ≤ (witnessed X T).card := by
  rw [← restrict_witnessed h T]
  exact card_le_card (filter_subset _ _)

private theorem strict_quotient {c : ℕ} (hc : 0 < c) (Y W : ℕ) :
    Y < c * W ↔ Y / c < W := by
  rw [Nat.mul_comm c W, Nat.div_lt_iff_lt_mul hc]

theorem check_blocks {c : ℕ} (hc : 0 < c) (X T : ℕ) :
    check c X T = true ↔
      ∀ q ∈ Icc 1 (X / c), q < (witnessed (q*c) T).card := by
  rw [check_iff]
  constructor
  · intro h q hq
    obtain ⟨hp,hu⟩ := mem_Icc.mp hq
    have hh := h (q*c) (Nat.mul_pos hp hc) ((Nat.le_div_iff_mul_le hc).mp hu)
    rw [strict_quotient hc, Nat.mul_div_cancel q hc] at hh
    exact hh
  · intro h Y hy hYX
    rw [strict_quotient hc]
    by_cases hz : Y / c = 0
    · rw [hz]
      exact initial_hit hy T
    · have hcut := Nat.div_mul_le_self Y c
      have hu := (Nat.le_div_iff_mul_le hc).mpr (hcut.trans hYX)
      exact (h (Y / c) (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hz,hu⟩)).trans_le
        (prefix_mono hcut T)

/-- With one start or zero steps the only possible witness is 1. -/
private theorem at_most_one (Y T : ℕ) (h : Y = 1 ∨ T = 0) :
    (witnessed Y T).card ≤ 1 := by
  have key (n : ℕ) (hn : n ∈ witnessed Y T) : n = 1 := by
    obtain ⟨hi,k,hk,he⟩ := (mem_witnessed Y T n).mp hn
    rcases h with hy | ht
    · obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      exact le_antisymm (hu.trans_eq hy) hl
    · rw [ht] at hk
      have hz := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (mem_range.mp hk))
      subst k
      exact he
  apply card_le_one.mpr
  intro u hu v hv
  exact (key u hu).trans (key v hv).symm

private theorem quick_pass {c X : ℕ} (h : X = 0 ∨ X < c) (T : ℕ) :
    check c X T = true := by
  apply (check_iff c X T).mpr
  intro Y hy hu
  rcases h with hx | hx
  · exact (Nat.not_lt_zero 0 (hy.trans_le (hu.trans_eq hx))).elim
  · have hm := Nat.mul_le_mul_left c (show 1 ≤ (witnessed Y T).card from initial_hit hy T)
    rw [Nat.mul_one] at hm
    exact (hu.trans_lt hx).trans_le hm

private theorem forced_quick {c X T : ℕ} (h : c ≤ 1 ∨ T = 0)
    (ht : check c X T = true) : X = 0 ∨ X < c := by
  by_cases hx : X = 0
  · exact Or.inl hx
  have hp := Nat.pos_of_ne_zero hx
  have hh := (check_iff c X T).mp ht
  rcases h with hc | hz
  · have hu := Nat.mul_le_mul hc (at_most_one 1 T (Or.inl rfl))
    rw [Nat.mul_one] at hu
    exact (not_lt_of_ge hu (hh 1 zero_lt_one hp)).elim
  · have hu := Nat.mul_le_mul_left c (at_most_one X T (Or.inr hz))
    rw [Nat.mul_one] at hu
    exact Or.inr ((hh X hp le_rfl).trans_le hu)

theorem check_time_zero (c X : ℕ) :
    check c X 0 = true ↔ X = 0 ∨ X < c :=
  ⟨forced_quick (Or.inr rfl), fun h => quick_pass h 0⟩

/-- Continue at start y+1, visiting exactly r new starts. -/
private def addHits (T : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | r+1, y, a =>
    addHits T r (y+1) (if Prefix.within T (y+1) = true then a+1 else a)

private theorem addHits_card (T r y : ℕ) :
    addHits T r y (witnessed y T).card = (witnessed (y+r) T).card := by
  induction r generalizing y with
  | zero => rfl
  | succ r ih =>
    have he : y+1+r = y+(r+1) := Nat.succ_add y r
    simp only [addHits, ← Prefix.card_next y T, ih (y+1), he]

/-- At the start of block q+1, y = q*c and a = W(y,T). The arithmetic
in the loop is addition and the one strict comparison per block. -/
private def blockScan (c T : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | r+1, q, y, a =>
    let hits := addHits T c y a
    decide (q+1 < hits) && blockScan c T r (q+1) (y+c) hits

private theorem blockScan_iff (c T r q : ℕ) :
    blockScan c T r q (q*c) (witnessed (q*c) T).card = true ↔
      ∀ j : ℕ, q < j → j ≤ q+r → j < (witnessed (j*c) T).card := by
  induction r generalizing q with
  | zero =>
    exact ⟨fun _ j hj hu => False.elim ((not_lt_of_ge hu) hj), fun _ => rfl⟩
  | succ r ih =>
    have he : q*c+c = (q+1)*c := (Nat.succ_mul q c).symm
    simp only [blockScan, addHits_card, he, Bool.and_eq_true, decide_eq_true_eq, ih (q+1)]
    exact Prefix.next_prefix (fun j => j < (witnessed (j*c) T).card) q r

private theorem run_blocks (c T b : ℕ) :
    blockScan c T b 0 0 0 = true ↔
      ∀ q ∈ Icc 1 b, q < (witnessed (q*c) T).card := by
  have hs : blockScan c T b 0 0 0 = true ↔
      ∀ j : ℕ, 0 < j → j ≤ b → j < (witnessed (j*c) T).card := by
    simpa only [Nat.zero_mul, Nat.zero_add, Prefix.empty_witnesses, card_empty]
      using blockScan_iff c T b 0
  rw [hs]
  exact ⟨fun h j hj => h j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2,
    fun h j hp hu => h j (mem_Icc.mpr ⟨hp,hu⟩)⟩

/-- Only complete blocks matter. The final partial block has the same
quotient as the last checked endpoint. There are no filtered witness sets. -/
def reducedCheck (c X T : ℕ) : Bool :=
  if X = 0 ∨ X < c then true
  else if c ≤ 1 ∨ T = 0 then false
  else blockScan c T (X/c) 0 0 0

private theorem same_bool {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem reducedCheck_eq (c X T : ℕ) : reducedCheck c X T = check c X T := by
  apply same_bool
  unfold reducedCheck
  by_cases hs : X = 0 ∨ X < c
  · rw [if_pos hs, quick_pass hs T]
  rw [if_neg hs]
  by_cases he : c ≤ 1 ∨ T = 0
  · rw [if_pos he]
    exact ⟨fun h => ((by decide : false ≠ true) h).elim,
      fun h => (hs (forced_quick he h)).elim⟩
  have hc : 1 < c := lt_of_not_ge (fun h => he (Or.inl h))
  rw [if_neg he, check_blocks (zero_lt_one.trans hc)]
  exact run_blocks c T (X / c)

example : reducedCheck 2 2 0 = false := by decide
example : reducedCheck 2 3 1 = true := by decide
example : reducedCheck 2 4 1 = false := by decide
example : reducedCheck 2 5 2 = true := by decide

theorem positive_iff_reduced :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔
      ∃ c : ℕ, 0 < c ∧ ∀ X : ℕ, ∃ T : ℕ, reducedCheck c X T = true := by
  simp only [reducedCheck_eq]
  exact positive_iff_checks

#print axioms reducedCheck_eq
#print axioms positive_iff_reduced
end CollatzDeltaOne.Positive.Trimmed.PrefixSchedule
