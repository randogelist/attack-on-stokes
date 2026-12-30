import CollatzReciprocal20.Spine.Core

/-!
# Multiplicity at a record minimum of the shortcut Collatz orbit

The time and the odd count are fixed. The record condition permits ties.
All estimates are over natural numbers, including at time zero.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace CollatzRS20

open CollatzAP

/-- The value at time `t` is no larger than any earlier value. -/
def IsRecord (t y n : ℕ) : Prop :=
  orbit t n = y ∧ ∀ i < t, y ≤ orbit i n

theorem IsRecord.le_start {t y n : ℕ} (hr : IsRecord t y n) : y ≤ n := by
  cases t with
  | zero =>
    have hn : n = y := hr.1
    exact hn.symm.le
  | succ t =>
    have h := hr.2 0 (Nat.zero_lt_succ t)
    exact h

private theorem record_count_shift (t n : ℕ) :
    oddCount (t + 1) n = oddCount t (H n) + n % 2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change oddCount (t + 1) n + orbit (t + 1) n % 2 =
      oddCount t (H n) + orbit t (H n) % 2 + n % 2
    rw [ih, orbit_succ_first]
    omega

private theorem record_H_scaled (n : ℕ) :
    2 * H n = 3 ^ (n % 2) * n + n % 2 := by
  by_cases he : n % 2 = 0
  · simp [H, he] <;> omega
  · have ho : n % 2 = 1 := by omega
    simp [H, ho] <;> omega

private theorem record_linear_step (t n : ℕ) :
    2 * (3 ^ oddCount t (H n) * H n) =
      3 ^ oddCount (t + 1) n * n + 3 ^ oddCount t (H n) * (n % 2) := by
  rw [record_count_shift, pow_add]
  calc
    _ = 3 ^ oddCount t (H n) * (2 * H n) := by ring
    _ = _ := by rw [record_H_scaled]; ring

/-- Clearing the denominator in
`y - t/3 ≤ 3^h n / 2^t ≤ y`. The bound does not require `t ≤ y`. -/
theorem record_scaled_bounds {t y n : ℕ} (hy : 0 < y) (hr : IsRecord t y n) :
    3 ^ oddCount t n * n ≤ 2 ^ t * y ∧
      3 * (2 ^ t * y) ≤ 3 * (3 ^ oddCount t n * n) + t * 2 ^ t := by
  induction t generalizing n with
  | zero =>
    have hn : n = y := hr.1
    subst n
    simp [oddCount]
  | succ t ih =>
    have ht : IsRecord t y (H n) := by
      constructor
      · rw [← orbit_succ_first]
        exact hr.1
      · intro i hi
        rw [← orbit_succ_first]
        exact hr.2 (i + 1) (Nat.succ_lt_succ hi)
    obtain ⟨hlin, hoff⟩ := ih ht
    have hstep := record_linear_step t n
    have hp : 2 ^ (t + 1) * y = 2 * (2 ^ t * y) := by
      rw [pow_succ]
      ring
    have hmain : 3 ^ oddCount (t + 1) n * n ≤ 2 ^ (t + 1) * y := by
      omega
    have hyn : y ≤ n := hr.le_start
    have hn : 0 < n := hy.trans_le hyn
    have hmult : 3 ^ oddCount (t + 1) n ≤ (2 : ℕ) ^ (t + 1) :=
      Nat.le_of_mul_le_mul_right (hmain.trans (Nat.mul_le_mul_left _ hyn)) hn
    have hcorr : 3 * (3 ^ oddCount t (H n) * (n % 2)) ≤ 2 ^ (t + 1) := by
      by_cases he : n % 2 = 0
      · simp [he]
      · have ho : n % 2 = 1 := by omega
        rw [record_count_shift, ho, pow_succ] at hmult
        rw [ho, mul_one, mul_comm 3]
        exact hmult
    have hcost : (t + 1) * 2 ^ (t + 1) = 2 * (t * 2 ^ t) + 2 ^ (t + 1) := by
      rw [pow_succ]
      ring
    exact ⟨hmain, by omega⟩

/-- The width of the interval of starts, with the factor `2*y` retained. -/
theorem record_diameter_le {X y t h a b : ℕ} (hy : 0 < y) (ht : t ≤ y)
    (hab : a ≤ b) (hbx : b ≤ X) (har : IsRecord t y a) (hbr : IsRecord t y b)
    (hac : oddCount t a = h) (hbc : oddCount t b = h) :
    (b - a) * (2 * y) ≤ t * X := by
  have ha := (record_scaled_bounds hy har).2
  have hb := (record_scaled_bounds hy hbr).1
  rw [hac] at ha
  rw [hbc] at hb
  have hdiff : 3 ^ h * (b - a) + 3 ^ h * a = 3 ^ h * b := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hab]
  have hgap : 3 * (3 ^ h * (b - a)) ≤ t * 2 ^ t := by omega
  have htime : t * 2 ^ t ≤ 2 ^ t * y := by
    rw [mul_comm t]
    exact Nat.mul_le_mul_left _ ht
  have haX := Nat.mul_le_mul_left ((3 : ℕ) ^ h) (hab.trans hbx)
  have hscale : 2 * (2 ^ t * y) ≤ 3 * (3 ^ h * X) := by omega
  have hclear : (b - a) * (2 * y) * 2 ^ t ≤ t * X * 2 ^ t := by
    calc
      _ = (b - a) * (2 * (2 ^ t * y)) := by ring
      _ ≤ (b - a) * (3 * (3 ^ h * X)) := Nat.mul_le_mul_left _ hscale
      _ = (3 * (3 ^ h * (b - a))) * X := by ring
      _ ≤ (t * 2 ^ t) * X := Nat.mul_le_mul_right _ hgap
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hclear (by positivity)

/-- Count starts at a fixed record value, time and number of odd inputs. -/
theorem record_card_le {X y t h : ℕ} (hy : 0 < y) (ht : t ≤ y) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n ≤ X ∧ IsRecord t y n ∧ oddCount t n = h) :
    s.card ≤ 1 + t * X / (2 * y) := by
  by_cases hne : s.Nonempty
  · let a := s.min' hne
    have ha : a ∈ s := s.min'_mem hne
    obtain ⟨_, har, hac⟩ := hs a ha
    have hsub : s ⊆ Finset.Icc a (a + t * X / (2 * y)) := by
      intro b hb
      obtain ⟨hbx, hbr, hbc⟩ := hs b hb
      have hab : a ≤ b := s.min'_le b hb
      have hd := record_diameter_le hy ht hab hbx har hbr hac hbc
      have hd' : b - a ≤ t * X / (2 * y) :=
        (Nat.le_div_iff_mul_le (by omega : 0 < 2 * y)).2 hd
      exact Finset.mem_Icc.mpr ⟨hab, by omega⟩
    calc
      s.card ≤ (Finset.Icc a (a + t * X / (2 * y))).card :=
        Finset.card_le_card hsub
      _ = 1 + t * X / (2 * y) := by rw [Nat.card_Icc]; omega
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [he]

/-- Integer form for summation without a floor function. -/
theorem record_card_mul_le {X y t h : ℕ} (hy : 0 < y) (ht : t ≤ y) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n ≤ X ∧ IsRecord t y n ∧ oddCount t n = h) :
    s.card * (2 * y) ≤ 2 * y + t * X := by
  calc
    _ ≤ (1 + t * X / (2 * y)) * (2 * y) :=
      Nat.mul_le_mul_right _ (record_card_le hy ht s hs)
    _ = 2 * y + t * X / (2 * y) * (2 * y) := by rw [add_mul, one_mul]
    _ ≤ _ := Nat.add_le_add le_rfl (Nat.div_mul_le_self (t * X) (2 * y))

end CollatzRS20
