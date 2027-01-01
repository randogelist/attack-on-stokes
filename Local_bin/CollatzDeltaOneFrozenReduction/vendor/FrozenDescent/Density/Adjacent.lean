/- Adapted from Level.Descent.Density.Adjacent by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Coupling.FairTail
public import FrozenDescent.Density.Budget

/-! A label invariant at large arguments changes rarely between consecutive integers. -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset CollatzPosDens.Level.FixedTime Fuse Fuse.Linear Fuse.Couple
open scoped Classical

noncomputable def lamp (F : ℕ → Prop) (x : ℕ) : ℝ := if F x then 1 else 0
noncomputable def edge (F : ℕ → Prop) (x : ℕ) : ℝ := |lamp F (x+1) - lamp F x|
noncomputable def changes (F : ℕ → Prop) (n : ℕ) : ℝ := ∑ x ∈ range n, edge F x

theorem lamp_mem (F : ℕ → Prop) (x : ℕ) : 0 ≤ lamp F x ∧ lamp F x ≤ 1 := by
  unfold lamp
  split <;> norm_num

theorem edge_small (F : ℕ → Prop) (x : ℕ) : edge F x ≤ 1 := by
  rw [edge, abs_sub_le_iff]
  constructor <;> linarith [lamp_mem F (x+1),lamp_mem F x]

private theorem lift_read (p : Pt) (b u : ℕ) :
    tmap (lift p (b + 2 * u)) = lift (adv b p) u := by
  have h : lift p (b + 2 * u) = lift p b + 2 * (3 ^ p.1 * u) := by
    unfold lift
    ring
  have he : lift p (b + 2 * u) % 2 = lift p b % 2 := by omega
  have hy : 2 * lift (adv b p) u =
      3 ^ (lift p b % 2) * lift p (b + 2 * u) + lift p b % 2 := by
    change 2 * ((adv b p).2 + 3 ^ (adv b p).1 * u) = _
    rw [mul_add, adv_state, adv_level, pow_add, h]
    ring
  unfold tmap
  rw [he]
  rcases (show lift p b % 2 = 0 ∨ lift p b % 2 = 1 by omega) with h0|h1
  · rw [h0, pow_zero, one_mul, add_zero] at hy
    rw [ite_eq_left h0]
    omega
  · rw [h1,pow_one] at hy
    rw [ite_eq_right (by omega)]
    omega

variable {F : ℕ → Prop} {k r c : ℕ}

theorem lamp_walk (hf : Stable F) (hc : 2 ^ 640 ≤ c) (hr : r < 2 ^ k) (p : Pt) :
    lamp F (lift p (r + 2 ^ k * c)) = lamp F (lift (walk k r p) c) := by
  induction k generalizing r p with
  | zero =>
    rw [show r = 0 by simpa using hr]
    simp only [pow_zero, one_mul, zero_add, walk]
  | succ k ih =>
    have hr' : r/2 < 2^k := by rw [pow_succ] at hr; omega
    have ht : r + 2^(k+1)*c = r%2 + 2*(r/2 + 2^k*c) := by
      rw [mul_add,←add_assoc, Nat.mod_add_div, pow_succ', mul_assoc]
    have h : 2 ^ 640 ≤ lift p (r + 2 ^ (k+1) * c) := by
      have h1 := Nat.le_mul_of_pos_left c (by positivity : 0 < (2:ℕ)^(k+1))
      have h2 := Nat.le_mul_of_pos_left (r + 2^(k+1)*c) (by positivity : 0 < (3:ℕ)^p.1)
      unfold lift
      omega
    have eq : lamp F (tmap (lift p (r + 2^(k+1)*c))) =
        lamp F (lift p (r + 2^(k+1)*c)) := by simp only [lamp, hf _ h]
    rw [← eq, ht, lift_read, walk]
    exact ih hr' _

theorem changes_period (hf : Stable F) (hc : 2 ^ 640 ≤ c) (k : ℕ) :
    ∑ r ∈ range (2 ^ k), edge F (2 ^ k * c + r) ≤
      (2:ℝ)^k * survive k (0,0) (0,1) := by
  rw [survive, mul_div_cancel₀ _ (by positivity : (2:ℝ)^k ≠ 0)]
  refine sum_le_sum fun r hr => ?_
  split
  next he =>
    have a := lamp_walk hf hc (mem_range.mp hr) (0,0)
    have b := lamp_walk hf hc (mem_range.mp hr) (0,1)
    rw [he] at a
    have e := a.trans b.symm
    simp only [lift, pow_zero, one_mul, zero_add] at e
    rw [edge, Nat.add_comm (2^k*c) r, Nat.add_comm _ 1, ← e, sub_self, abs_zero]
  next => exact edge_small F _

theorem changes_many (hf : Stable F) (k c : ℕ) :
    changes F (2 ^ k * c) ≤
      (2:ℝ)^k * min (c : ℝ) (2^640) + (2:ℝ)^k * c * survive k (0,0) (0,1) := by
  induction c with
  | zero => simp [changes]
  | succ c ih =>
    rw [changes, Nat.mul_succ, sum_range_add]
    change changes F (2 ^ k * c) + _ ≤ _
    rw [Nat.cast_succ]
    by_cases hh : 2 ^ 640 ≤ c
    · have hr : (2:ℝ)^640 ≤ c := by exact_mod_cast hh
      rw [min_eq_right hr] at ih
      rw [min_eq_right (by linarith : (2:ℝ)^640 ≤ c+1)]
      linarith only [ih, changes_period hf hh k]
    · have hr : (c:ℝ) + 1 ≤ 2 ^ 640 := by exact_mod_cast Nat.lt_of_not_ge hh
      rw [min_eq_left (by linarith : (c:ℝ) ≤ 2 ^ 640)] at ih
      rw [min_eq_left hr]
      have hs : ∑ r ∈ range (2 ^ k), edge F (2 ^ k * c + r) ≤ (2:ℝ)^k := by
        refine (sum_le_sum (s := range (2 ^ k)) (g := fun _ => (1:ℝ))
          (fun _ _ => edge_small _ _)).trans_eq ?_
        simp
      have hn := mul_nonneg (by positivity : (0:ℝ) ≤ 2^k) (survive_nonneg k (0,0) (0,1))
      linarith only [hs,ih,hn]

end CollatzLocal.Descent
end
