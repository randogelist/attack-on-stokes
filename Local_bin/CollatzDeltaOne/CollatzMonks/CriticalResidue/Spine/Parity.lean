import CollatzMonks.CriticalResidue.Spine.Base

namespace CollatzMonks.CriticalResidue
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000

/-! The same parity count is used for eventual hits and for bounded time. -/

private theorem even_step (i : ℕ) : step (2*i) = i := by
  unfold step
  split <;> omega

private theorem odd_step (i : ℕ) : step (2*i+1) = 2*(3*i+2) := by
  unfold step
  split <;> omega

private theorem hitBy_next {x : ℕ} (hx : x ≠ 1) (T : ℕ) :
    hitBy (T+1) x ↔ hitBy T (step x) := by
  constructor
  · rintro ⟨k, hk, h⟩
    cases k with
    | zero => exact False.elim (hx h)
    | succ k =>
      rw [Function.iterate_succ_apply] at h
      exact ⟨k, Nat.le_of_succ_le_succ hk, h⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨k+1, Nat.succ_le_succ hk, by rw [Function.iterate_succ_apply, h]⟩

theorem even_timed (T i : ℕ) : hitBy (T+1) (2*i) ↔ hitBy T i := by
  rw [hitBy_next (by omega : 2*i ≠ 1), even_step]

/-- At i=0 the start 1 already succeeds, whereas 2 needs one step. -/
theorem odd_timed (T i : ℕ) (hT : 1 ≤ T) :
    hitBy (T+2) (2*i+1) ↔ hitBy T (3*i+2) := by
  by_cases hi : i = 0
  · subst i
    exact iff_of_true ⟨0, Nat.zero_le _, rfl⟩ ⟨1, hT, rfl⟩
  · change hitBy ((T+1)+1) (2*i+1) ↔ hitBy T (3*i+2)
    rw [hitBy_next (by omega : 2*i+1 ≠ 1) (T+1),
      odd_step, even_timed]

theorem even_eventual (i : ℕ) : reachesOne (2*i) ↔ reachesOne i := by
  constructor
  · rintro ⟨k,h⟩
    exact hitBy_eventual ((even_timed k i).mp ⟨k, by omega, h⟩)
  · rintro ⟨k,h⟩
    exact hitBy_eventual ((even_timed k i).mpr ⟨k, le_rfl, h⟩)

theorem odd_eventual (i : ℕ) : reachesOne (2*i+1) ↔ reachesOne (3*i+2) := by
  constructor
  · rintro ⟨k,h⟩
    exact hitBy_eventual ((odd_timed (k+1) i (by omega)).mp ⟨k, by omega, h⟩)
  · rintro ⟨k,h⟩
    exact hitBy_eventual ((odd_timed (k+1) i (by omega)).mpr ⟨k, by omega, h⟩)

private def incl (P : ℕ → Prop) (n : ℕ) := ((Icc 1 n).filter P).card
private def initial (P : ℕ → Prop) (n : ℕ) := ((range n).filter P).card

private theorem incl_succ (P : ℕ → Prop) (n : ℕ) :
    incl P (n+1) = incl P n + (if P (n+1) then 1 else 0) := by
  have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext x
    simp only [mem_insert, mem_Icc]
    omega
  unfold incl
  have hn : n+1 ∉ (Icc 1 n).filter P := by simp
  rw [he, filter_insert]
  by_cases hp : P (n+1)
  · simp only [if_pos hp, card_insert_of_notMem hn]
  · simp only [if_neg hp, Nat.add_zero]

private theorem initial_succ (P : ℕ → Prop) (n : ℕ) :
    initial P (n+1) = initial P n + (if P n then 1 else 0) := by
  unfold initial
  have hn : n ∉ (range n).filter P := by simp
  rw [range_add_one, filter_insert]
  by_cases hp : P n
  · simp only [if_pos hp, card_insert_of_notMem hn]
  · simp only [if_neg hp, Nat.add_zero]

private theorem parity_count (P Q R : ℕ → Prop)
    (even : ∀ i, P (2*i) ↔ Q i) (odd : ∀ i, P (2*i+1) ↔ R i) (n : ℕ) :
    incl P (2*n) = incl Q n + initial R n := by
  induction n with
  | zero => simp [incl, initial]
  | succ n ih =>
    have h2 : P (2*n+1+1) ↔ Q (n+1) := by
      rw [show 2*n+1+1 = 2*(n+1) by omega]
      exact even (n+1)
    rw [show 2*(n+1) = 2*n+1+1 by omega, incl_succ P (2*n+1),
      incl_succ P (2*n), incl_succ Q n, initial_succ R n, ih]
    simp only [h2, odd n]
    omega

theorem count_split (n : ℕ) : count (2*n) = count n + apCount 3 2 n :=
  parity_count reachesOne reachesOne (fun i => reachesOne (3*i+2))
    even_eventual odd_eventual n

theorem timed_split (T n : ℕ) (hT : 1 ≤ T) :
    timedCount (T+2) (2*n) = timedCount (T+1) n + apHits T n :=
  parity_count (hitBy (T+2)) (hitBy (T+1)) (fun i => hitBy T (3*i+2))
    (even_timed (T+1)) (fun i => odd_timed T i hT) n

end
end CollatzMonks.CriticalResidue
