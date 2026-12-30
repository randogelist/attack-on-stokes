import CollatzDeltaOne.ShortCut.Prefix.Spine.Orbit

/-! Cancel the dyadic multiplier once at the start of the search. The
cutoff and required count then double together at a fixed horizon. -/
namespace CollatzDeltaOne.ShortCut.Prefix
set_option autoImplicit false
set_option maxHeartbeats 850000

/-- At most n+1 counter calls. A successful current slot stops the search. -/
def scanCounts (c : Counter) (T : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, X, Y => decide (Y ≤ c X T)
  | n+1, X, Y => if Y ≤ c X T then true else scanCounts c T n (2*X) (2*Y)

theorem scanCounts_iff (c : Counter) (T n X Y : ℕ) :
    scanCounts c T n X Y = true ↔
      ∃ i : ℕ, i ≤ n ∧ 2^i * Y ≤ c (2^i * X) T := by
  induction n generalizing X Y with
  | zero =>
    rw [scanCounts, decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨0,le_rfl,by simpa only [pow_zero,one_mul] using h⟩
    · rintro ⟨i,hi,h⟩
      have hz : i = 0 := by omega
      simpa only [hz,pow_zero,one_mul] using h
  | succ n ih =>
    rw [scanCounts]
    by_cases h : Y ≤ c X T
    · rw [if_pos h]
      exact ⟨fun _ => ⟨0,by omega,by simpa only [pow_zero,one_mul] using h⟩,fun _ => rfl⟩
    rw [if_neg h, ih]
    constructor
    · rintro ⟨i,hi,hu⟩
      exact ⟨i+1,by omega,by simpa only [pow_succ,Nat.mul_assoc] using hu⟩
    · rintro ⟨i,hi,hu⟩
      cases i with
      | zero => exact (h (by simpa only [pow_zero,one_mul] using hu)).elim
      | succ i =>
        exact ⟨i,by omega,by simpa only [pow_succ,Nat.mul_assoc] using hu⟩

theorem cancel_slot (c : Counter) {k r : ℕ} (hk : k ≤ r) (i : ℕ) :
    2^i * 2^(r-k) ≤ c (2^i * 2^r) (32*r) ↔
      2^(r+i) ≤ 2^k * c (2^(r+i)) (32*r) := by
  have he : 2^(r+i) = (2:ℕ)^i * 2^r := by rw [Nat.add_comm r i, pow_add]
  have hp : (2:ℕ)^k * (2^i * 2^(r-k)) = 2^(r+i) := by
    rw [← pow_add (2:ℕ) i (r-k), ← pow_add (2:ℕ) k (i+(r-k)),
      show k+(i+(r-k)) = r+i by omega]
  constructor
  · intro h
    have hh := Nat.mul_le_mul_left ((2:ℕ)^k) h
    rw [hp, ← he] at hh
    exact hh
  · intro h
    apply le_of_mul_le_mul_left _ (pow_pos (by decide : 0 < (2:ℕ)) k)
    rw [hp, ← he]
    exact h

/-- The immediate success branch is justified for counters including 1.
The next theorem states the requirement explicitly. -/
def shiftCheck (c : Counter) (k r : ℕ) : Bool :=
  if r ≤ k then true else scanCounts c (32*r) (15*r) (2^r) (2^(r-k))

theorem shiftCheck_iff (c : Counter) (hone : ∀ r : ℕ, 0 < c (2^r) (32*r))
    (k r : ℕ) : shiftCheck c k r = true ↔ checkBlock c (2^k) r = true := by
  rw [shiftCheck, checkBlock_iff]
  by_cases hr : r ≤ k
  · rw [if_pos hr]
    have hc : 2^k ≤ 2^k * c (2^r) (32*r) := by
      have h : 1 ≤ c (2^r) (32*r) := hone r
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left ((2:ℕ)^k) h
    exact ⟨fun _ => ⟨r,le_rfl,by omega,(Nat.pow_le_pow_right (by decide) hr).trans hc⟩,
      fun _ => rfl⟩
  rw [if_neg hr, scanCounts_iff]
  have hk : k ≤ r := by omega
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨r+i,by omega,by omega,(cancel_slot c hk i).mp h⟩
  · rintro ⟨j,hj,hu,h⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
    exact ⟨i,by omega,(cancel_slot c hk i).mpr h⟩

theorem shift_all (k r : ℕ) :
    shiftCheck fastAll k r = true ↔ checkBlock allStarts (2^k) r = true := by
  have he : fastAll = allStarts := funext fun X => funext (fastAll_eq X)
  rw [he]
  exact shiftCheck_iff allStarts all_one k r

theorem shift_odd (k r : ℕ) :
    shiftCheck fastOdd k r = true ↔ checkBlock oddStarts (2^k) r = true := by
  have he : fastOdd = oddStarts := funext fun X => funext (fastOdd_eq X)
  rw [he]
  exact shiftCheck_iff oddStarts odd_one k r

/-- For k = 1, all r ≥ 2 reduce to a half-count with no multiplier. -/
def halfTest (c : Counter) : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ i : ℕ, i ≤ 15*r ∧
    2^i * 2^(r-1) ≤ c (2^i * 2^r) (32*r)

theorem halfTest_iff (c : Counter) :
    halfTest c ↔ ∀ r : ℕ, shiftCheck c 1 r = true := by
  constructor
  · intro h r
    by_cases hr : r ≤ 1
    · rw [shiftCheck,if_pos hr]
    rw [shiftCheck,if_neg hr,scanCounts_iff]
    exact h r (by omega)
  · intro h r hr
    have hh := h r
    rw [shiftCheck,if_neg (by omega : ¬ r ≤ 1),scanCounts_iff] at hh
    exact hh

end CollatzDeltaOne.ShortCut.Prefix
