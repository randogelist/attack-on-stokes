-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Climb
public import R7Descent.Density.Ends

/-! Iterating a signed threshold crossing over a finite stack of octaves. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide

open CollatzPosDens.Level.FixedTime

variable {a b B P n k t i h p : ℕ} {f g : ℕ → ℝ}

theorem observe_split {e : ℕ → ℝ} (he : ∀ x, e x = f x + g x) (B k n P : ℕ) :
    observe B k n P e = observe B k n P f + observe B k n P g := by
  unfold observe
  simp_rw [he, mul_add, sum_add_distrib]

theorem shift_stack (ha : 0 < a) (hb : B ≤ a) (hp : 2 ^ p * (3 * a) ≤ P)
    (hd : 3 ^ n ∣ a) (hk : 2 ^ 40 ≤ k) (hm : k ^ 2 ≤ n)
    (h1 : ∀ x, |g x| ≤ 1) (h2 : ∀ x, g x ≠ 0 → 3 * a ≤ x ∧ x < 2 ^ p * (3 * a)) :
    observe B k n (6 * P) (g ∘ tmap) - observe B k n (6 * P) g ≤
      (p : ℝ) * (1700000 / (n : ℝ) ^ 2) := by
  induction p generalizing a g with
  | zero =>
    have h0 : ∀ x, g x = 0 := by
      intro x
      by_contra hx
      have := h2 x hx
      simp at this
      omega
    simp [observe, Function.comp_apply, h0]
  | succ p ih =>
    let l := fun x => if x < 6 * a then g x else 0
    let r := fun x => if x < 6 * a then 0 else g x
    have he (x : ℕ) : g x = l x + r x := by unfold l r; split <;> simp
    have hl : Tested a l := by
      refine ⟨fun x => ?_, ?_⟩
      · unfold l
        split
        · exact h1 x
        · norm_num
      intro x hx
      unfold l at hx
      split at hx
      · have := h2 _ hx
        omega
      · contradiction
    have hr (x : ℕ) : |r x| ≤ 1 := by
      unfold r
      split
      · norm_num
      · exact h1 x
    have eq : 2 ^ (p + 1) * (3 * a) = 2 ^ p * (3 * (2 * a)) := by rw [pow_succ]; ring
    rw [eq] at hp
    have hr' (x : ℕ) (hx : r x ≠ 0) : 3 * (2 * a) ≤ x ∧ x < 2 ^ p * (3 * (2 * a)) := by
      unfold r at hx
      split at hx
      · contradiction
      · rw [← eq]
        exact ⟨by omega, (h2 _ hx).2⟩
    have e2 := ih (a := 2 * a) (by omega) (by omega) hp (dvd_mul_of_dvd_right hd _) hr hr'
    have hp' : 3 * a ≤ P := le_trans (by omega)
      ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ p)).trans hp)
    have hn : 92000 ≤ n := by have := (fourth_root hk hm).2.2; omega
    have e1 := (le_abs_self _).trans (shift_bound ha hb hp' hn hd hl hk hm)
    rw [observe_split (e := g ∘ tmap) (f := l ∘ tmap) (g := r ∘ tmap) (fun x => he (tmap x)),
      observe_split he, Nat.cast_succ]
    linarith only [e1, e2]

noncomputable def crossed (a i x : ℕ) : ℝ := step a x - step a (advance x i)

theorem state_floor (x t : ℕ) : x ≤ 2 ^ t * advance x t :=
  (Nat.le_mul_of_pos_left _ (by positivity)).trans (advance_lower x t)

theorem crossed_span (hi : i ≤ h) (x : ℕ) (hx : crossed (2 ^ h * a) i x ≠ 0) :
    3 * a ≤ x ∧ x < 2 ^ (2 * h) * (3 * a) := by
  have h1 : advance x i ≤ 2 ^ h * x :=
    (state_growth ..).trans (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide) hi))
  have h2 : x ≤ 2 ^ h * advance x i :=
    (state_floor ..).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi))
  have h3 := Nat.le_mul_of_pos_left (3 * a) (show 0 < 2 ^ h by positivity)
  have h4 := Nat.le_mul_of_pos_left (2 ^ h * (3 * a)) (show 0 < 2 ^ h by positivity)
  rw [two_mul, pow_add, mul_assoc]
  unfold crossed step at hx
  rw [Nat.mul_left_comm 3 (2 ^ h)] at hx
  split at hx <;> split at hx
  · exact (hx (sub_self _)).elim
  · exact ⟨by omega, h2.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))⟩
  · exact ⟨Nat.le_of_mul_le_mul_left (le_trans (by assumption) h1) (by positivity), by omega⟩
  · exact (hx (sub_self _)).elim

theorem accumulate (ha : 0 < a) (hb : B ≤ a) (hp : 2 ^ (2 * h) * (3 * a) ≤ P)
    (hd : 3 ^ n ∣ a) (hk : 2 ^ 40 ≤ k) (hm : k ^ 2 ≤ n) (hi : i ≤ h) :
    observe B k n (6 * P) (crossed (2 ^ h * a) i) ≤
      i * (observe B k n (6 * P) (cross (2 ^ h * a)) + (2 * h : ℕ) * (1700000 / (n : ℝ) ^ 2)) := by
  induction i with
  | zero => simp [observe, crossed, advance]
  | succ i ih =>
    have hh := Nat.le_of_succ_le hi
    have hs := shift_stack ha hb hp hd hk hm
      (g := crossed (2 ^ h * a) i) (fun x => step_diff ..) (crossed_span hh)
    have he (x : ℕ) : crossed (2 ^ h * a) (i + 1) x =
        cross (2 ^ h * a) x + (crossed (2 ^ h * a) i ∘ tmap) x := by
      simp only [crossed, cross, Function.comp_apply, advance, Function.iterate_succ_apply]
      ring
    rw [observe_split he, Nat.cast_succ]
    linarith only [hs, ih hh]

end CollatzLocal.Power
end
