-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import Level.Five.ClockTrace
public import R7Descent.Base.PassageSeedLift

/-!
# Reserving the last inverse letter above a threshold

Doubling the odd target until it reaches the threshold costs less than
one extra factor of two. The last inverse letter absorbs that scale and
reserves a factor of two for every accelerated step still to be routed.
-/

@[expose] public section
namespace CollatzLocal.Gate
open CollatzPosDens FourRoute

private theorem dyadic_scale {b B : ℕ} (hb : 0 < b) (hbB : b ≤ B) :
    ∃ c : ℕ, B ≤ 2 ^ c * b ∧ 2 ^ c * b < 2 * B := by
  have hex : ∃ c : ℕ, B ≤ 2 ^ c * b :=
    ⟨B, Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hb)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  generalize he : Nat.find hex = c
  cases c with
  | zero =>
    rw [pow_zero, one_mul]
    omega
  | succ c =>
    have h : ¬ B ≤ 2 ^ c * b := Nat.find_min hex (show c < Nat.find hex by omega)
    rw [pow_succ', Nat.mul_assoc]
    omega

/-- The exact number of halvings in the last inverse step comes from
the valuation of the odd input's image under `3x+1`. -/
private theorem last_letter {b u : ℕ} (hb : Odd b) (ho : Odd u) (hend : collatzAccel u = b) :
    ∃ e : ℕ, Trace b u 1 e := by
  have h := two_pow_mul_collatzAccel u
  rw [hend] at h
  set e := padicValNat 2 (3 * u + 1)
  have he : 1 ≤ e := by
    by_contra! hzero
    rw [show e = 0 by omega, pow_zero, one_mul] at h
    have hou := Nat.odd_iff.mp ho
    have hob := Nat.odd_iff.mp hb
    omega
  refine ⟨e, ?_⟩
  simpa only [Nat.zero_add] using (Trace.refl hb.pos).letter he ho h.symm

theorem lift_unit {b B : ℕ} (hb : Odd b) (hu : ¬ 3 ∣ b) (hbB : b ≤ B) (r : ℕ) :
    ∃ u e : ℕ, Odd u ∧ ¬ 3 ∣ u ∧ 2 ^ r * (4 * B) < u ∧ u ≤ 2 ^ (r + 10) * B ∧
      Trace b u 1 e := by
  obtain ⟨c, hc, hc'⟩ := dyadic_scale hb.pos hbB
  obtain ⟨u, ho, hz, hl, hh, hend⟩ := Passage.raised_unit hb hu (r + c)
  obtain ⟨e, he⟩ := last_letter hb ho hend
  refine ⟨u, e, ho, hz, ?_, ?_, he⟩
  · calc
      _ ≤ 2 ^ r * (4 * (2 ^ c * b)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)
      _ = 2 ^ (r + c) * (4 * b) := by rw [pow_add]; ring
      _ < u := hl
  · calc
      _ ≤ 2 ^ (r + c + 9) * b := hh
      _ = 2 ^ (r + 9) * (2 ^ c * b) := by
        rw [show r + c + 9 = r + 9 + c by omega, pow_add (2 : ℕ) (r + 9) c, Nat.mul_assoc]
      _ ≤ 2 ^ (r + 9) * (2 * B) := Nat.mul_le_mul_left _ hc'.le
      _ = 2 ^ (r + 10) * B := by rw [← Nat.mul_assoc, ← pow_succ]

private theorem log_ratio {m b t : ℕ} (hb : 0 < b) (ht : 2 ^ m * b ≤ t) :
    (m : ℝ) ≤ Real.logb 2 ((t : ℝ) / b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hp : (2 : ℝ) ^ m ≤ (t : ℝ) / b := by
    rw [le_div_iff₀ hb']
    exact_mod_cast ht
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hp
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h

private theorem ordinary_cost {b t r E : ℕ} (hb : 0 < b) (h : Trace b t r E)
    (he : 2 * r ≤ E) :
    ((r + E : ℕ) : ℝ) ≤ Real.logb 2 ((t : ℝ) / b) + 3 * (r : ℝ) := by
  have hl := log_ratio hb (h.lower he)
  rw [Nat.cast_sub he] at hl
  push_cast at hl ⊢
  linarith only [hl]

/-- Joining the paths preserves the strict margin through all but the
last accelerated move. Both clocks end at the prescribed odd target. -/
theorem assemble {b B u t e r E : ℕ} (hb : Odd b) (hbB : b ≤ B) (ho : Odd u) (ht : Odd t)
    (hr : 10 ≤ r) (he : 2 * (r + 1) ≤ E)
    (hl : 2 ^ r * (4 * B) < u) (hh : u ≤ 2 ^ (r + 10) * B)
    (hu : Trace b u 1 e) (h : Trace u t r E) :
    1024 ≤ t ∧ 4 * B ≤ t ∧ t ≤ 2 ^ (E + (r + 10)) * B ∧
    ((E - 2 * r : ℕ) : ℝ) ≤ Real.logb 2 ((t : ℝ) / B) ∧
    collatzAccel^[r + 1] t = b ∧ (∀ i < r + 1, B < collatzAccel^[i] t) ∧
    ∃ k : ℕ, collatz^[k] t = b ∧
      (k : ℝ) ≤ Real.logb 2 ((t : ℝ) / b) + 3 * ((r + 1 : ℕ) : ℝ) := by
  have hB : 0 < B := hb.pos.trans_le hbB
  have hf : Trace b t (r + 1) (e + E) := by
    rw [Nat.add_comm r 1]
    exact hu.trans h
  have hg : ∀ i ≤ r, 4 * B < collatzAccel^[i] t :=
    fun _ hi => Passage.before_raised ht (h.accel ho ht) hl hi
  have hlo := h.lower (by omega)
  have hut := (Nat.le_mul_of_pos_left u (Nat.two_pow_pos _)).trans hlo
  have hBu : B ≤ u := (Nat.le_mul_of_pos_left B (by decide : 0 < 4)).trans
    ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans hl.le)
  refine ⟨?_, (hg 0 (Nat.zero_le _)).le, ?_, log_ratio hB ?_, hf.accel hb ht, ?_,
    (r + 1) + (e + E), hf.ordinary, ordinary_cost hb.pos hf (by omega)⟩
  · have hp : 0 < 4 * B := Nat.mul_pos (by decide) hB
    have hn : 2 ^ 10 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    exact hn.trans ((Nat.le_mul_of_pos_right _ hp).trans (hl.le.trans hut))
  · calc
      _ ≤ 2 ^ E * u := h.bounds.2
      _ ≤ 2 ^ E * (2 ^ (r + 10) * B) := Nat.mul_le_mul_left _ hh
      _ = _ := by rw [pow_add (2 : ℕ) E (r + 10), Nat.mul_assoc]
  · exact (Nat.mul_le_mul_left _ hBu).trans hlo
  · exact fun i hi => (Nat.le_mul_of_pos_left B (by decide : 0 < 4)).trans_lt
      (hg i (Nat.le_of_lt_succ hi))

end CollatzLocal.Gate
end
