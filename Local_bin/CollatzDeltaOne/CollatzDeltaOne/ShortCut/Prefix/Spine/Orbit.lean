import CollatzDeltaOne.ShortCut.Prefix.Spine.Fast

/-! Test a single ordinary orbit once, stopping on its first visit to 1.
An odd departure may use two ordinary steps only when both are available. -/
namespace CollatzDeltaOne.ShortCut.Prefix
open CollatzDensity Finset
set_option autoImplicit false
set_option maxHeartbeats 850000

/-- The budget T includes times zero through T. -/
def hitBy : ℕ → ℕ → Bool
  | 0, n => decide (n = 1)
  | 1, n => if n = 1 then true else decide (C n = 1)
  | t+2, n =>
    if n = 1 then true
    else if n%2 = 0 then hitBy (t+1) (n/2)
    else hitBy t ((3*n+1)/2)

private theorem hitBy_even (t n : ℕ) (he : n%2 = 0) :
    hitBy (t+1) n = hitBy t (n/2) := by
  have hn : n ≠ 1 := by omega
  cases t with
  | zero => simp only [hitBy, if_neg hn, C, if_pos he]
  | succ t => rw [hitBy, if_neg hn, if_pos he]

/-- At an odd start the skipped intermediate value 3n+1 is even,
so the ordinary one-step recurrence is exact. -/
theorem hitBy_succ (t n : ℕ) :
    hitBy (t+1) n = if n = 1 then true else hitBy t (C n) := by
  cases t with
  | zero => simp only [hitBy]
  | succ t =>
    by_cases hn : n = 1
    · simp only [hitBy, if_pos hn]
    by_cases he : n%2 = 0
    · rw [if_neg hn, hitBy_even (t+1) n he, C, if_pos he]
    · have hp : (3*n+1)%2 = 0 := by omega
      rw [if_neg hn, hitBy, if_neg hn, if_neg he, C, if_neg he, hitBy_even t (3*n+1) hp]

theorem hitBy_iff (T n : ℕ) :
    hitBy T n = true ↔ ∃ k ∈ range (T+1), ordinaryOrbit k n = 1 := by
  induction T generalizing n with
  | zero =>
    rw [hitBy, decide_eq_true_eq]
    constructor
    · exact fun h => ⟨0, mem_range.mpr (by decide), h⟩
    · rintro ⟨k,hk,h⟩
      have hu := mem_range.mp hk
      have hz : k = 0 := by omega
      subst k
      exact h
  | succ T ih =>
    rw [hitBy_succ]
    by_cases hn : n = 1
    · rw [if_pos hn]
      exact ⟨fun _ => ⟨0, mem_range.mpr (by omega), hn⟩, fun _ => rfl⟩
    rw [if_neg hn, ih]
    have shift (k : ℕ) : ordinaryOrbit (k+1) n = ordinaryOrbit k (C n) :=
      ordinaryOrbit_add k 1 n
    constructor
    · rintro ⟨k,hk,h⟩
      have hu := mem_range.mp hk
      exact ⟨k+1,mem_range.mpr (by omega),(shift k).trans h⟩
    · rintro ⟨k,hk,h⟩
      have hu := mem_range.mp hk
      cases k with
      | zero => exact (hn h).elim
      | succ k => exact ⟨k,mem_range.mpr (by omega),(shift k).symm.trans h⟩

theorem mem_witnessed_fast (X T n : ℕ) :
    n ∈ witnessed X T ↔ n ∈ Icc 1 X ∧ hitBy T n = true := by
  rw [mem_witnessed, hitBy_iff]

def fastAll (X T : ℕ) : ℕ :=
  ((Icc 1 X).filter (fun n => hitBy T n = true)).card

/-- Generate the X odd starts directly. No even start is tested. -/
def fastOdd (X T : ℕ) : ℕ :=
  ((range X).filter (fun a => hitBy T (2*a+1) = true)).card

theorem fastAll_eq (X T : ℕ) : fastAll X T = allStarts X T := by
  unfold fastAll allStarts
  apply congrArg Finset.card
  ext n
  rw [mem_filter, mem_witnessed_fast]

private def oddInput : ℕ ↪ ℕ :=
  ⟨fun a => 2*a+1, fun a b h => by change 2*a+1 = 2*b+1 at h; omega⟩

theorem fastOdd_eq (X T : ℕ) : fastOdd X T = oddStarts X T := by
  let S := (range X).filter (fun a => hitBy T (2*a+1) = true)
  have he : S.map oddInput = (witnessed (2*X) T).filter (fun n => n%2 = 1) := by
    ext n
    rw [mem_filter, mem_witnessed_fast, mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨hr,hh⟩ := mem_filter.mp ha
      have hu := mem_range.mp hr
      change (2*a+1 ∈ Icc 1 (2*X) ∧ hitBy T (2*a+1) = true) ∧ (2*a+1)%2 = 1
      exact ⟨⟨mem_Icc.mpr ⟨by omega,by omega⟩,hh⟩,by omega⟩
    · rintro ⟨⟨hx,hh⟩,ho⟩
      obtain ⟨_,hu⟩ := mem_Icc.mp hx
      have hn : 2*(n/2)+1 = n := by omega
      refine ⟨n/2,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,hn⟩
      rw [hn]
      exact hh
  change S.card = ((witnessed (2*X) T).filter (fun n => n%2 = 1)).card
  rw [← he, card_map]

end CollatzDeltaOne.ShortCut.Prefix
