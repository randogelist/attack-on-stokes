import CollatzDeltaOne.HarvestTransfer.Spine.Clock

/-!
A finite test using ordinary iterations. The endpoints n and T can
depend on precision k. This time is independent of the centered clock.
-/
namespace CollatzDeltaOne.HarvestTransfer.Project
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- An ordinary trace through time T inclusive. Stop on the first hit. -/
def seen : ℕ → ℕ → Bool
  | 0, x => decide (x = 1)
  | T+1, x => if x = 1 then true else seen T (step x)

def unresolved (m b n T : ℕ) : ℕ :=
  ((range n).filter fun i => seen T (m*i+b) = false).card

def test (m b k n T : ℕ) : Bool :=
  decide (k ≤ n ∧ k * unresolved m b n T < n)

def Witnesses (m b : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ n T : ℕ, test m b k n T = true

theorem seen_iff (T x : ℕ) : seen T x = true ↔ byTime T x := by
  induction T generalizing x with
  | zero =>
    rw [seen, decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨0, le_rfl, h⟩
    · rintro ⟨k,hk,h⟩
      have hk' : k = 0 := by omega
      subst k
      exact h
  | succ T ih =>
    by_cases hx : x = 1
    · subst x
      exact iff_of_true (by simp [seen]) ⟨0, Nat.zero_le _, rfl⟩
    rw [seen, if_neg hx, ih]
    constructor
    · rintro ⟨k,hk,h⟩
      exact ⟨k+1,Nat.succ_le_succ hk,by rw [Function.iterate_succ_apply, h]⟩
    · rintro ⟨k,hk,h⟩
      cases k with
      | zero => exact (hx h).elim
      | succ k =>
        rw [Function.iterate_succ_apply] at h
        exact ⟨k,Nat.le_of_succ_le_succ hk,h⟩

theorem seen_mono {T U x : ℕ} (hTU : T ≤ U) (h : seen T x = true) :
    seen U x = true := by
  obtain ⟨k, hk, hh⟩ := (seen_iff T x).mp h
  exact (seen_iff U x).mpr ⟨k, hk.trans hTU, hh⟩

/-- Extending the deadline can only remove unresolved indices. -/
theorem unresolved_antitone (m b n : ℕ) : Antitone (unresolved m b n) := by
  intro T U hTU
  unfold unresolved
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hr, hU⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hr, ?_⟩
  cases hT : seen T (m*i+b) with
  | false => rfl
  | true =>
    have hh := seen_mono hTU hT
    rw [hh] at hU
    cases hU

/-- A passing row stays valid at any later deadline. -/
theorem test_mono {m b k n T U : ℕ} (hTU : T ≤ U)
    (ht : test m b k n T = true) : test m b k n U = true := by
  rw [test, decide_eq_true_eq] at ht ⊢
  exact ⟨ht.1, lt_of_le_of_lt (Nat.mul_le_mul_left k (unresolved_antitone m b n hTU)) ht.2⟩

theorem unbounded_iff (m b : ℕ) :
    (∀ K : ℕ, ∃ k n T : ℕ, K ≤ k ∧ test m b k n T = true) ↔ Witnesses m b := by
  constructor
  · intro h K _
    obtain ⟨k,n,T,hk,ht⟩ := h K
    rw [test, decide_eq_true_eq] at ht
    refine ⟨n,T,?_⟩
    rw [test, decide_eq_true_eq]
    exact ⟨hk.trans ht.1, lt_of_le_of_lt (Nat.mul_le_mul_right _ hk) ht.2⟩
  · intro h K
    obtain ⟨n,T,ht⟩ := h (K+1) (Nat.succ_pos K)
    exact ⟨K+1,n,T,Nat.le_succ K,ht⟩

end CollatzDeltaOne.HarvestTransfer.Project
