-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Base.Height

/-!
# The height needed to keep earlier odd states above the threshold

Adding one to the state makes the accelerated growth bound purely
multiplicative, with ratio 3/2. The inverse letter is chosen at this
scale. Its factor of 3^r cancels the factor consumed by the trace.
-/

@[expose] public section
namespace CollatzLocal.Gate
open CollatzPosDens FourRoute

private theorem next_growth {t : ℕ} (ht : Odd t) :
    2 * (collatzAccel t + 1) ≤ 3 * (t + 1) := by
  have he := two_pow_mul_collatzAccel t
  have h₁ := Nat.odd_iff.mp ht
  have h₂ := Nat.odd_iff.mp (odd_collatzAccel t)
  have hv : 1 ≤ padicValNat 2 (3 * t + 1) := by
    by_contra! hv
    rw [show padicValNat 2 (3 * t + 1) = 0 by omega, pow_zero, one_mul] at he
    omega
  have hp : 2 ≤ 2 ^ padicValNat 2 (3 * t + 1) :=
    Nat.pow_le_pow_right (show 0 < 2 by decide) hv
  have hmul := Nat.mul_le_mul_right (collatzAccel t) hp
  omega

theorem accel_shift_growth {t : ℕ} (ht : Odd t) (r : ℕ) :
    2 ^ r * (collatzAccel^[r] t + 1) ≤ 3 ^ r * (t + 1) := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, pow_succ' (2 : ℕ), Nat.mul_assoc]
    calc
      _ ≤ 2 * (3 ^ r * (collatzAccel t + 1)) := Nat.mul_le_mul_left _ (ih (odd_collatzAccel t))
      _ = 3 ^ r * (2 * (collatzAccel t + 1)) := by rw [Nat.mul_left_comm]
      _ ≤ 3 ^ r * (3 * (t + 1)) := Nat.mul_le_mul_left _ (next_growth ht)
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

theorem guard_shift {t u r B : ℕ} (ht : Odd t) (hend : collatzAccel^[r] t = u)
    (hu : 3 ^ r * (B + 1) < 2 ^ r * (u + 1)) {i : ℕ} (hi : i ≤ r) :
    B < collatzAccel^[i] t := by
  have ho : Odd (collatzAccel^[i] t) := by
    cases i with
    | zero => exact ht
    | succ i => rw [Function.iterate_succ_apply']; exact odd_collatzAccel _
  have hg := accel_shift_growth ho (r - i)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi, hend] at hg
  by_contra! hle
  apply hu.not_ge
  calc
    _ = 2 ^ i * (2 ^ (r - i) * (u + 1)) := by
      rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hi]
    _ ≤ 3 ^ i * (3 ^ (r - i) * (B + 1)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
        (hg.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hle)))
    _ = _ := by rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hi]

private theorem dyadic_window {x y : ℕ} (hx : 0 < x) (hxy : x < y) :
    ∃ f : ℕ, 1 ≤ f ∧ y ≤ 2 ^ f * x ∧ 2 ^ f * x < 2 * y := by
  have hex : ∃ f : ℕ, y ≤ 2 ^ f * x :=
    ⟨y, Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hx)⟩
  have he := Nat.find_spec hex
  generalize hh : Nat.find hex = f at he
  cases f with
  | zero => rw [pow_zero, one_mul] at he; omega
  | succ f =>
    have h : ¬ y ≤ 2 ^ f * x := Nat.find_min hex (show f < Nat.find hex by omega)
    refine ⟨f + 1, by omega, he, ?_⟩
    rw [pow_succ', Nat.mul_assoc]
    omega

/-- Both residue classes 4 and 7 give a unit after subtracting one and
dividing by three. At most three more doublings are needed. -/
private theorem unit_window (v : ℕ) (hv : ¬ 3 ∣ v) :
    ∃ j ≤ 3, v * 2 ^ j % 9 = 4 ∨ v * 2 ^ j % 9 = 7 := by
  have h : ∀ a : Fin 9, ¬ 3 ∣ a.val →
      ∃ j : Fin 4, a.val * 2 ^ j.val % 9 = 4 ∨ a.val * 2 ^ j.val % 9 = 7 := by
    decide +kernel
  obtain ⟨j, hj⟩ := h ⟨v % 9, Nat.mod_lt _ (by decide)⟩ (show ¬ 3 ∣ v % 9 by omega)
  refine ⟨j.val, Nat.le_of_lt_succ j.isLt, ?_⟩
  have hm : v * 2 ^ j.val % 9 = (v % 9) * 2 ^ j.val % 9 := by
    rw [Nat.mul_mod (v % 9), Nat.mod_mod, Nat.mul_mod v]
  rw [hm]
  exact hj

theorem lift_shift {b B : ℕ} (hb : Odd b) (hu : ¬ 3 ∣ b) (hbB : b ≤ B) (r : ℕ) :
    ∃ u e : ℕ, Odd u ∧ ¬ 3 ∣ u ∧ 3 ^ r * (B + 1) < 2 ^ r * (u + 1) ∧
      2 ^ r * u ≤ 32 * (3 ^ r * B) ∧ Trace b u 1 e := by
  let D := 3 ^ r * (B + 1)
  have hB : 0 < B := hb.pos.trans_le hbB
  have hx : 0 < 2 ^ r * b := Nat.mul_pos (Nat.two_pow_pos _) hb.pos
  have hx' : 2 ^ r * b ≤ D :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (by omega)
  obtain ⟨f, hf, hl, hh⟩ := dyadic_window hx (show 2 ^ r * b < 3 * D by omega)
  have hv : ¬ 3 ∣ 2 ^ f * b := by
    intro hd
    exact (by decide : ¬ 3 ∣ 2)
      (Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp hd).resolve_right hu))
  obtain ⟨j, hj, hmod⟩ := unit_window _ hv
  let e := f + j
  have he : 1 ≤ e := hf.trans (Nat.le_add_right _ _)
  have hm : 2 ^ e * b % 9 = 4 ∨ 2 ^ e * b % 9 = 7 := by
    rwa [show 2 ^ e * b = 2 ^ f * b * 2 ^ j by unfold e; rw [pow_add, mul_right_comm]]
  let u := 2 ^ e * b / 3
  have hunit : ¬ 3 ∣ u := by unfold u; omega
  have hu' : 3 * u + 1 = 2 ^ e * b := by unfold u; omega
  have ho : Odd u := by
    have hp : Even (2 ^ e * b) := (Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_right _
    obtain ⟨n, hn⟩ := hp
    rw [Nat.odd_iff]
    omega
  have hs : 2 ^ r * (3 * u + 1) = 2 ^ j * (2 ^ f * (2 ^ r * b)) := by
    rw [hu']
    unfold e
    rw [pow_add]
    ring
  have hl' : 3 * D ≤ 2 ^ r * (3 * u + 1) := by
    rw [hs]
    exact hl.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have hh' : 2 ^ r * (3 * u + 1) ≤ 8 * (2 * (3 * D)) := by
    rw [hs]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hj) hh.le
  have hD : D ≤ 2 * (3 ^ r * B) := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (2 ^ r) 3] at hl' hh'
  have hp := Nat.two_pow_pos r
  refine ⟨u, e, ho, hunit, ?_, ?_, ?_⟩
  · change D < _
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · omega
  · simpa only [Nat.zero_add] using (Trace.refl hb.pos).letter he ho hu'

theorem price_shift {u t r E B : ℕ} (h : Trace u t r E)
    (hu : 2 ^ r * u ≤ 32 * (3 ^ r * B)) (hr : r ≤ E) :
    t ≤ 2 ^ (E - r + 5) * B := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3 ^ r)
  calc
    _ ≤ 2 ^ E * u := trace_three h
    _ = 2 ^ (E - r) * (2 ^ r * u) := by
      rw [← Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hr]
    _ ≤ 2 ^ (E - r) * (32 * (3 ^ r * B)) := Nat.mul_le_mul_left _ hu
    _ = _ := by rw [pow_add]; ring

end CollatzLocal.Gate
end
