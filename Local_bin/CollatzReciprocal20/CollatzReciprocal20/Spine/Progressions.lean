import CollatzReciprocal20.Spine.Lifts

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace CollatzRS20
open Finset CollatzAP
open scoped Classical

noncomputable def hits (t : ℕ) (g p : ℕ → Prop) (Y : ℕ) :=
  ∑ i ∈ range Y, if p (i+1) then bit (g (orbit t (i+1))) else 0

def PeriodicOn (p : ℕ → Prop) (t : ℕ) : Prop :=
  ∀ a k : ℕ, p (a + period t * k) ↔ p a

private theorem sum_periods (f : ℕ → ℕ) (q L : ℕ) :
    ∑ i ∈ range (q*L), f (i+1) =
      ∑ i ∈ range q, ∑ k ∈ range L, f (i+1+q*k) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp only [sum_range_succ (n := L)]
    rw [sum_add_distrib]
    refine congrArg (fun z : ℕ => (∑ i ∈ range q, ∑ k ∈ range L, f (i+1+q*k)) + z) ?_
    refine sum_congr rfl ?_
    intro i _
    rw [show q*L + i + 1 = i+1+q*L by omega]

private theorem hits_periods {p : ℕ → Prop} {t : ℕ} (hp : PeriodicOn p t)
    (L : ℕ) (g : ℕ → Prop) :
    hits t g p (period t*L) =
      ∑ i ∈ range (period t), if p (i+1) then
        row L g (oddCount t (i+1)) (orbit t (i+1)) else 0 := by
  unfold hits
  rw [sum_periods (fun a => if p a then bit (g (orbit t a)) else 0)]
  refine sum_congr rfl ?_
  intro i _
  by_cases h : p (i+1)
  · simp only [hp (i+1), h, if_true, orbit_period, row]
  · simp only [hp (i+1), h, if_false, sum_const_zero]

theorem hits_compare {p : ℕ → Prop} {t : ℕ} (hp : PeriodicOn p t)
    (L : ℕ) (g : ℕ → Prop) :
    hits t g p (period t*L) ≤ testSum t p (row L g) + period t ∧
    testSum t p (row L g) ≤ hits t g p (period t*L) + period t := by
  let f := fun i : ℕ => if p (i+1) then
    row L g (oddCount t (i+1)) (orbit t (i+1)) else 0
  let w := fun i : ℕ => if p (i+1) then
    row L g (oddCount t (i+1)) (tag t (i+1)) else 0
  have hb (i : ℕ) (hi : i ∈ range (period t)) :
      f i ≤ w i + 1 ∧ w i ≤ f i + 1 := by
    dsimp only [f,w,tag]
    by_cases h : p (i+1)
    · rw [if_pos h, if_pos h]
      exact row_mod L g (first_period_lt (Nat.succ_le_of_lt (mem_range.mp hi)))
    · simp [h]
  rw [hits_periods hp]
  constructor
  · have hh := sum_le_sum (s := range (period t)) (fun i hi => (hb i hi).1)
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at hh
    exact hh
  · have hh := sum_le_sum (s := range (period t)) (fun i hi => (hb i hi).2)
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at hh
    exact hh

private theorem hits_clamp (t Y L : ℕ) (g p : ℕ → Prop)
    (hlo : period t * L ≤ Y) (hhi : Y < period t * L + period t) :
    hits t g p (period t*L) ≤ hits t g p Y ∧
    hits t g p Y ≤ hits t g p (period t*L) + period t := by
  let f := fun i : ℕ => if p (i+1) then bit (g (orbit t (i+1))) else 0
  have he : hits t g p Y = hits t g p (period t*L) +
      ∑ i ∈ range (Y - period t*L), f (period t*L + i) := by
    unfold hits
    simpa only [Nat.add_sub_of_le hlo] using
      (sum_range_add f (period t*L) (Y - period t*L))
  have hs : (∑ i ∈ range (Y - period t*L), f (period t*L + i)) ≤ period t := by
    calc
      _ ≤ ∑ _i ∈ range (Y - period t*L), 1 := by
        apply sum_le_sum
        intro i _
        dsimp only [f]
        split
        · exact bit_le _
        · decide
      _ ≤ _ := by simp only [sum_const,card_range,nsmul_eq_mul,mul_one]; omega
  omega

private theorem classTwo_periodic (t : ℕ) : PeriodicOn classTwo t := by
  intro a k
  unfold classTwo period
  rw [Nat.mul_assoc]
  omega

theorem hits_of_lifts {t D Y : ℕ} (mix : LiftTest t D)
    (hc' : 14 * D * period t ≤ Y) (g : ℕ → Prop) :
    3 * D * hits t g classTwo Y ≤ D * hits t g allStarts Y + Y := by
  let L := Y / period t
  have hpos : 0 < period t := by unfold period; positivity
  have hlo : period t * L ≤ Y := Nat.mul_div_le Y (period t)
  have hhi : Y < period t * L + period t := by
    have hh := Nat.mod_add_div Y (period t)
    have ht := Nat.mod_lt Y hpos
    dsimp only [L]
    omega
  have hq : 3 * (L * 2^t) ≤ Y := by
    rw [show 3 * (L * 2^t) = period t * L by unfold period; ring]
    exact hlo
  have hl := (hits_clamp t Y L g classTwo hlo hhi).2
  have hr := (hits_clamp t Y L g allStarts hlo hhi).1
  have hs := (hits_compare (classTwo_periodic t) L g).1
  have ha := (hits_compare (show PeriodicOn allStarts t from fun _ _ => Iff.rfl) L g).2
  have h₁ := Nat.mul_le_mul_left D hl
  have h₂ := Nat.mul_le_mul_left D hr
  have h₃ := Nat.mul_le_mul_left D hs
  have h₄ := Nat.mul_le_mul_left D ha
  have h₅ := mix L (row L g) (row_le L g)
  simp only [Nat.mul_add] at h₁ h₃ h₄
  rw [Nat.mul_assoc] at hc' h₅ ⊢
  omega

end CollatzRS20
