import CollatzDeltaOne.Monks.RozierLBH.Spine.Statement

/-! Integer estimates on the actual shortcut orbit. -/
namespace CollatzDeltaOne.Monks.RozierLBH

open CollatzAP
set_option autoImplicit false

theorem positive_orbit {n : ℕ} (hn : 0 < n) (j : ℕ) : 0 < orbit j n := by
  induction j with
  | zero => exact hn
  | succ j ih =>
    rw [orbit_succ, H]
    split <;> omega

theorem count_le (j n : ℕ) : oddSteps j n ≤ j := by
  induction j generalizing n with
  | zero => simp [oddSteps]
  | succ j ih =>
    rw [oddSteps]
    have h := ih (H n)
    split <;> omega

/-- The factor 2^7 pays for one odd input since 16 * 5^4 ≤ 128 * 3^4. -/
theorem step_fourth {x : ℕ} (hx : 1 < x) :
    2^4 * (H x)^4 ≤ 2^(7 * (if x % 2 = 0 then 0 else 1 : ℕ)) * x^4 := by
  by_cases he : x % 2 = 0
  · have hh : 2 * H x = x := by rw [H, if_pos he]; omega
    rw [if_pos he, Nat.mul_zero, pow_zero, one_mul, ← mul_pow, hh] <;> exact le_rfl
  · have hh : 3 * H x ≤ 5 * x := by rw [H, if_neg he]; omega
    have hu := Nat.pow_le_pow_left hh 4
    rw [mul_pow, mul_pow] at hu
    rw [if_neg he, Nat.mul_one]
    norm_num at hu ⊢
    omega

/-- Telescoping until the last input, with no restriction on the endpoint. -/
theorem prefix_fourth (j n : ℕ) (h : ∀ i : ℕ, i < j → 1 < orbit i n) :
    2^(4*j) * (orbit j n)^4 ≤ 2^(7 * oddSteps j n) * n^4 := by
  induction j generalizing n with
  | zero => simp [oddSteps]
  | succ j ih =>
    have hx : 1 < n := h 0 (Nat.succ_pos j)
    have ht : ∀ i : ℕ, i < j → 1 < orbit i (H n) := by
      intro i hi
      rw [← orbit_succ_first]
      exact h (i + 1) (Nat.succ_lt_succ hi)
    let e : ℕ := if n % 2 = 0 then 0 else 1
    have hs : 2^4 * (H n)^4 ≤ 2^(7*e) * n^4 := step_fourth hx
    rw [orbit_succ_first, oddSteps, Nat.mul_add 4 j 1, Nat.mul_one,
      pow_add, Nat.mul_add 7, pow_add]
    calc
      _ = 2^4 * (2^(4*j) * (orbit j (H n))^4) := by ac_rfl
      _ ≤ 2^4 * (2^(7 * oddSteps j (H n)) * (H n)^4) :=
        Nat.mul_le_mul_left _ (ih (H n) ht)
      _ = 2^(7 * oddSteps j (H n)) * (2^4 * (H n)^4) := by ac_rfl
      _ ≤ 2^(7 * oddSteps j (H n)) * (2^(7*e) * n^4) :=
        Nat.mul_le_mul_left _ hs
      _ = _ := by rw [Nat.mul_assoc]

/-- Every prefix that has stayed at or above its start has at least 4/7 odds. -/
theorem count_floor {n j : ℕ} (hn : 1 < n)
    (h : ∀ i : ℕ, i ≤ j → n ≤ orbit i n) : 4*j ≤ 7 * oddSteps j n := by
  have ht := prefix_fourth j n (fun i hi => hn.trans_le (h i hi.le))
  have hp : 0 < n^4 := Nat.pow_pos (by omega)
  have hw : 2^(4*j) * n^4 ≤ 2^(7 * oddSteps j n) * n^4 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h j le_rfl) 4)).trans ht
  have he : (2 : ℕ)^(4*j) ≤ 2^(7 * oddSteps j n) :=
    Nat.le_of_mul_le_mul_right hw hp
  by_contra hlt
  exact (not_lt_of_ge he)
    (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (lt_of_not_ge hlt))

end CollatzDeltaOne.Monks.RozierLBH
