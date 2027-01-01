/- Adapted from Level.Descent.Density.Pin by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Rare

/-! The harmonic cost of one prescribed time and count. -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset CollatzLocal.Rival CollatzLocal.Slide

noncomputable def rate (z : ℕ) : ℝ := if 2 ^ 640 ≤ z then 25 else 39

theorem rate_pos (z : ℕ) : 0 < rate z := by unfold rate; split <;> norm_num

theorem rate_room {z : ℕ} (hz : 128 ≤ z) :
    49 * z ≤ 2 * rate z * ((z : ℝ) - 47) := by
  unfold rate
  split
  · next h =>
      have : (2350 : ℝ) ≤ z := by
        exact_mod_cast (show 2350 ≤ 2 ^ 640 by decide +kernel).trans h
      linarith
  · have : (128 : ℝ) ≤ z := by exact_mod_cast hz
    linarith

def Pinned (z t x : ℕ) : Prop :=
  Odd x ∧ 2 ^ 218000 ≤ x ∧ x < 2 ^ 238000 ∧
  gain x t ≤ 1 ∧ gain x t * x ≤ z ∧ (z : ℝ) ≤ gain x t * x + 47

variable {z t k : ℕ} {S : Finset ℕ}

theorem pin_one (hz : 128 ≤ z) (h : ∀ x ∈ S, Pinned z t x ∧ oddCount x t = k) :
    harm S ≤ rate z / z := by
  rcases S.eq_empty_or_nonempty with h0|ne
  · rw [h0, harm, sum_empty]
    exact div_nonneg (rate_pos _).le (Nat.cast_nonneg _)
  let a := S.min' ne
  let b := S.max' ne
  have ha : a ∈ S := min'_mem S ne
  have hb : b ∈ S := max'_mem S ne
  obtain ⟨⟨oa,_,_,ga,_,za⟩,ka⟩ := h a ha
  obtain ⟨⟨ob,_,_,_,zb,_⟩,kb⟩ := h b hb
  have hb' : gain b t = gain a t := by rw [gain, gain, ka, kb]
  rw [hb'] at zb
  have apos : 0 < (a : ℝ) := Nat.cast_pos.mpr oa.pos
  have gpos := gain_pos a t
  have zpos : (0 : ℝ) < z := Nat.cast_pos.mpr (by omega)
  have width : 2 * (S.card : ℝ) + a ≤ b + 2 := by
    exact_mod_cast parity_size (S := S) (a := a) (b := b)
      (fun x hx => ⟨(h _ hx).1.1, min'_le _ _ hx, le_max' _ _ hx⟩)
      (min'_le _ _ hb) oa ob
  have mul : 2 * (S.card : ℝ) * ((z : ℝ) - 47) ≤ 49 * (a : ℝ) := by
    calc
      _ ≤ 2 * (S.card : ℝ) * (gain a t * a) :=
        mul_le_mul_of_nonneg_left (by linarith only [za]) (by positivity)
      _ = ((2 * (S.card : ℝ) + a) * gain a t - a * gain a t) * a := by ring
      _ ≤ 49 * (a : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ apos.le
        linarith only [mul_le_mul_of_nonneg_right width gpos.le, za, zb, ga]
  calc
    harm S ≤ ∑ _x ∈ S, 1 / (a : ℝ) := by
      refine sum_le_sum fun x hx => one_div_le_one_div_of_le apos ?_
      exact Nat.cast_le.mpr (min'_le _ _ hx)
    _ = (S.card : ℝ) / a := by rw [sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ _ := by
      rw [div_le_div_iff₀ apos zpos]
      apply le_of_mul_le_mul_right _ (show 0 < 2 * ((z : ℝ) - 47) by
        have : (128 : ℝ) ≤ z := by exact_mod_cast hz
        linarith)
      linarith only [mul_le_mul_of_nonneg_right mul zpos.le,
        mul_le_mul_of_nonneg_right (rate_room hz) apos.le]

end CollatzLocal.Descent
end
