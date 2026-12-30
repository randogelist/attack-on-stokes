import CollatzDeltaOne.Spine.Cut

/-! Every residue modulo a power of three contains an actual ancestor
of 4. The number of steps is uniform in the residue. -/
namespace CollatzDeltaOne.Positive

open CollatzAP Inverse
set_option autoImplicit false
set_option maxHeartbeats 900000

private theorem power_lift (q : ℕ) :
    ∃ c : ℕ, 4 ^ (3 ^ q : ℕ) = 1 + 3 * 3^q * (1 + 3*c) := by
  induction q with
  | zero => exact ⟨0, by decide⟩
  | succ q ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + 3^q * (1 + 3*c)^2 + (3^q)^2 * (1 + 3*c)^3, ?_⟩
    rw [pow_succ 3 q, pow_mul, hc]
    ring

private theorem jump (q x : ℕ) :
    pivot (3^q) x % (3 * 3^q) = (x + 3^q) % (3 * 3^q) := by
  have hp : 0 < (3:ℕ)^q := by positivity
  obtain ⟨c,hc⟩ := power_lift q
  apply pivot_jump
  · rw [hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · have he : (4 ^ (3 ^ q : ℕ) - 1) / 3 = 3^q + 3 * 3^q * c := by
      rw [hc, Nat.add_sub_cancel_left, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
      ring
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem digit (x a m : ℕ) (h : x % m = a % m) :
    ∃ r : ℕ, r ≤ 2 ∧ (x + r*m) % (3*m) = a % (3*m) := by
  let r := (a / m % 3 + 3 - x / m % 3) % 3
  have hr : r ≤ 2 := by unfold r; omega
  have ht : (x/m + r) % 3 = (a/m) % 3 := by unfold r; omega
  have step (b u : ℕ) :
      (b + u*m) % (3*m) = (b + (u%3)*m) % (3*m) := by
    have hu : b + u*m = (b + (u%3)*m) + (3*m)*(u/3) := by
      calc
        _ = b + (u%3 + 3*(u/3))*m := by rw [Nat.mod_add_div]
        _ = _ := by ring
    rw [hu, Nat.add_mul_mod_self_left]
  refine ⟨r, hr, ?_⟩
  calc
    _ = (x%m + (x/m + r)*m) % (3*m) := by
      rw [Nat.add_mul, Nat.mul_comm (x/m), ← Nat.add_assoc, Nat.mod_add_div]
    _ = (a%m + (a/m)*m) % (3*m) := by
      rw [step (x%m), h, ht, ← step (a%m) (a/m)]
    _ = _ := by rw [Nat.mul_comm (a/m), Nat.mod_add_div]

private theorem pivot_sum (u v x : ℕ) : pivot (u+v) x = pivot u (pivot v x) := by
  induction u with
  | zero => simp [pivot]
  | succ u ih => rw [Nat.succ_add, pivot, ih, pivot]

theorem pivot_onto (q a : ℕ) :
    ∃ k : ℕ, k < 3^q ∧ pivot k 5 % 3^q = a % 3^q := by
  induction q with
  | zero => exact ⟨0, by decide, by rw [pow_zero]; omega⟩
  | succ q ih =>
    obtain ⟨k, hk, ha⟩ := ih
    obtain ⟨r, hr, he⟩ := digit _ _ _ ha
    rw [pow_succ' 3 q]
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · exact ⟨k, by omega, by simpa using he⟩
    · exact ⟨3^q + k, by omega, by rw [pivot_sum, jump]; simpa using he⟩
    · refine ⟨3^q + (3^q + k), by omega, ?_⟩
      rw [pivot_sum, pivot_sum, jump, ← Nat.mod_add_mod, jump, Nat.mod_add_mod,
        Nat.add_assoc, ← two_mul]
      exact he

theorem pivot_layer (k : ℕ) : pivot k 5 ∈ layer (2*k+2) := by
  rw [mem_layer_iff]
  induction k with
  | zero => decide
  | succ k ih =>
    have ho := pivot_odd k 5 (by decide)
    have h : orbit 3 (4 * pivot k 5 + 1) = H (pivot k 5) := by
      have h₁ : H (4 * pivot k 5 + 1) = 6 * pivot k 5 + 2 := by
        unfold H; split <;> omega
      have h₂ : H (6 * pivot k 5 + 2) = 3 * pivot k 5 + 1 := by
        unfold H; split <;> omega
      have h₃ : H (3 * pivot k 5 + 1) = H (pivot k 5) := by
        unfold H; split <;> split <;> omega
      simp only [orbit, h₁, h₂, h₃]
    rw [pivot, show 2*k.succ+2 = (2*k+1)+3 by omega, orbit_add, h]
    rw [show 2*k+2 = (2*k+1)+1 by omega, orbit_succ_first] at ih
    exact ih

theorem layer_onto (q a : ℕ) :
    ∃ s y : ℕ, s ≤ 2 * 3^q ∧ y ∈ layer s ∧ y % 3^q = a % 3^q := by
  obtain ⟨k,hk,ha⟩ := pivot_onto q a
  exact ⟨2*k+2, pivot k 5, by omega, pivot_layer k, ha⟩

end CollatzDeltaOne.Positive
