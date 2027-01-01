/- Adapted from Level.Descent.Density.Growth by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Budget

/-! Near the observation scale all the earlier states stay above the ceiling. -/

@[expose] public section
namespace CollatzLocal.Descent
open CollatzPosDens.Level.FixedTime CollatzLocal.Rival CollatzLocal.Slide

theorem growth (x t : ℕ) :
    2 ^ oddCount x t * (advance x t + 1) ≤ 3 ^ oddCount x t * (x + 1) := by
  induction t with
  | zero => simp [oddCount, advance]
  | succ t ih =>
    have h : 2 ^ (advance x t % 2) * (advance x (t + 1) + 1) ≤
        3 ^ (advance x t % 2) * (advance x t + 1) := by
      rw [Slide.add]
      generalize advance x t = y
      change 2 ^ (y % 2) * (tmap y + 1) ≤ 3 ^ (y % 2) * (y + 1)
      rcases Nat.mod_two_eq_zero_or_one y with e|e <;> simp [tmap, e] <;> omega
    rw [show oddCount x (t + 1) = oddCount x t + advance x t % 2 from rfl, pow_add, pow_add,
      mul_assoc, mul_right_comm (3 ^ oddCount x t)]
    exact (Nat.mul_le_mul_left _ h).trans (by
      rw [← mul_assoc, mul_right_comm _ (3 ^ _)]
      exact Nat.mul_le_mul_right _ ih)

theorem stays {x t : ℕ} (hj : oddCount x t ≤ 117000)
    (hx : scale ≤ advance x t) : 2 ^ 640 ≤ x := by
  have he : 2 ^ 117000 * (advance x t + 1) ≤ 3 ^ 117000 * (x + 1) := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hj
    rw [hm, pow_add, pow_add, mul_right_comm, mul_right_comm (3 ^ _)]
    exact Nat.mul_le_mul (growth x t) (Nat.pow_le_pow_left (by decide) _)
  have ha : 2 ^ 117000 ≤ x + 1 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (3 : ℕ) ^ 117000 by positivity)
    rw [mul_comm]
    apply le_trans _ he
    apply Nat.mul_le_mul_left
    exact (Nat.le_mul_of_pos_left (3 ^ 117000) (show 0 < 1024 by decide)).trans
      (hx.trans (Nat.le_succ _))
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by decide : 640 < 117000)
  exact Nat.le_of_lt_succ (h.trans_le ha)

theorem earlier {x i t : ℕ} (hi : i ≤ t) (hj : oddCount x t ≤ 117000)
    (hx : scale ≤ advance x t) : 2 ^ 640 ≤ advance x i := by
  refine stays (t := t - i) ?_ ?_
  · have hh := joint x i (t - i)
    rw [Nat.add_sub_of_le hi] at hh
    omega
  · rwa [← Slide.add, Nat.add_sub_of_le hi]

theorem Stable.back {F : ℕ → Prop} (hf : Stable F) {x t : ℕ}
    (hj : oddCount x t ≤ 117000) (hx : scale ≤ advance x t) :
    ∀ i ≤ t, F (advance x i) ↔ F x := by
  intro i
  induction i with
  | zero => exact fun _ => Iff.rfl
  | succ i ih =>
    intro hi
    rw [Slide.add]
    exact (hf _ (earlier (Nat.le_of_succ_le hi) hj hx)).trans (ih (by omega))

end CollatzLocal.Descent
end
