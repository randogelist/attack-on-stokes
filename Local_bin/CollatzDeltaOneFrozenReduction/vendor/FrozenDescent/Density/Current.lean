/- Adapted from Level.Descent.Density.Current by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Growth

/-! Discounted transport of the signed crossing indicator. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset CollatzPosDens.Level.FixedTime CollatzLocal.Rival CollatzLocal.Slide
open scoped Classical

noncomputable def mark (x : ℕ) : ℝ := if scale ≤ x then 1 else 0
def active (j : ℕ) := 87000 ≤ j ∧ j < 117000

noncomputable def charge (F : ℕ → Prop) (k x : ℕ) : ℝ :=
  if active k ∧ F x then (mark x - mark (tmap x)) / x else 0

noncomputable def flow (F : ℕ → Prop) (t k x : ℕ) : ℝ :=
  gain x t * charge F (k + oddCount x t) (advance x t)

noncomputable def discount (x t : ℕ) : ℝ := gain x t / advance x t

variable {x k t : ℕ} {F : ℕ → Prop}

theorem adv_next (x t : ℕ) : advance x (t + 1) = tmap (advance x t) := by
  rw [Slide.add]
  rfl

theorem odd_next (x t : ℕ) :
    oddCount x (t + 1) = oddCount x t + advance x t % 2 := rfl

theorem flow_step (F : ℕ → Prop) (t k x : ℕ) :
    flow F (t + 1) k x = (3 : ℝ) ^ (x % 2) / 2 * flow F t (k + x % 2) (tmap x) := by
  unfold flow
  rw [Nat.add_comm t 1, gain_add, joint, Slide.add, show advance x 1 = tmap x from rfl,
    show oddCount x 1 = x % 2 by simp [oddCount], ← Nat.add_assoc, mul_assoc]
  simp [gain, oddCount]

theorem discount_nonneg (x t : ℕ) : 0 ≤ discount x t :=
  div_nonneg (gain_pos _ _).le (Nat.cast_nonneg _)

theorem discount_step (hx : 0 < x) (t : ℕ) : discount x (t + 1) ≤ discount x t := by
  have pos (i : ℕ) : 0 < (advance x i : ℝ) := by exact_mod_cast state_pos hx i
  have he : gain (advance x t) 1 * advance x t ≤ (advance x (t + 1) : ℝ) := by
    rw [Slide.add]
    exact gain_le (advance x t) 1
  rw [discount, discount, gain_add, div_le_div_iff₀ (pos _) (pos _), mul_assoc]
  exact mul_le_mul_of_nonneg_left he (gain_pos _ _).le

theorem flow_origin (hf : Stable F) (x t : ℕ) :
    flow F t 0 x =
      if active (oddCount x t) ∧ F x then
        discount x t * (mark (advance x t) - mark (advance x (t + 1))) else 0 := by
  rw [flow, charge, zero_add, ← adv_next]
  by_cases hj : active (oddCount x t)
  · have hn : oddCount x (t + 1) ≤ 117000 := by
      rw [odd_next]
      unfold active at hj
      omega
    by_cases hx : scale ≤ advance x t ∨ scale ≤ advance x (t + 1)
    · have he : F (advance x t) ↔ F x := hx.elim
        (fun h => hf.back hj.2.le h _ le_rfl) (fun h => hf.back hn h _ (by omega))
      simp only [he, discount]
      split <;> ring
    · simp [mark, show ¬scale ≤ advance x t from fun h => hx (.inl h),
        show ¬scale ≤ advance x (t + 1) from fun h => hx (.inr h)]
  · simp [hj]

end CollatzLocal.Descent
end
