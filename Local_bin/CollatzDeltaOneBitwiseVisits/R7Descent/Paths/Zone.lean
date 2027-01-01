-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Extract

/-! The resulting bound on the weighted mass of all the landing positions. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide

variable {j k t : ℕ}

def zone (k t : ℕ) := Ico (3 * gate k t) (2 ^ (span k) * (3 * gate k t))

private theorem account {K : ℝ} (h : 2 ^ 40 ≤ K) :
    128 * K * (15000000 / K ^ 2 + 2 * (128 * K) * (1700000 / (K ^ 2) ^ 2)) +
        2 * (128 * K) * (2000 / (K ^ 2) ^ 2) + (8 * K + 4) * (1500000 / K ^ 2) ≤ 2 ^ 32 / K := by
  have h0 : 0 < K := by linarith
  field_simp
  linarith only [h, mul_le_mul_of_nonneg_right h h0.le, sq_nonneg K]

theorem weighted_zone (hj : 1 ≤ j) (hk : k = 2 ^ j) (big : 2 ^ 40 ≤ k) (t : ℕ) :
    ∑ x ∈ zone k t, weight (2 ^ (312 * j)) k k x ≤ 2 ^ 32 / (k : ℝ) := by
  let a := foot k t
  let B := 2 ^ (312 * j)
  let h := 128 * k
  let n := k ^ 2
  let P := cover a h
  have ge : gate k t = 2 ^ h * a := rfl
  have ha : 0 < a := foot_pos ..
  have hg : 0 < gate k t := gate_pos ..
  have high : 3 * gate k t ≤ P := by
    unfold P cover
    rw [ge, Nat.mul_left_comm 3 (2 ^ h)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hd : 3 ^ n ∣ a := pow_dvd_pow _ (by omega : k ^ 2 ≤ k ^ 2 + t + 1)
  have hn : k ≤ n := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) k
  have hp : 92000 ≤ k := by omega
  have hc := climb_bound hj hk big high
  have hf := accumulate ha (foot_big hk big t)
    (show 2 ^ (2 * h) * (3 * a) ≤ P from le_rfl) hd big le_rfl (le_refl h)
  have hz := unsigned ha big hd B
  let E := fun x => |rho k x - rho n x| / (x : ℝ)
  have hz' : ∑ x ∈ zone k t, E x ≤ (span k : ℝ) * (1500000 / (k : ℝ) ^ 2) := by
    apply octave_sum (dvd_mul_of_dvd_right ((pow_dvd_pow 3
      (show k ^ 2 ≤ k ^ 2 + t + 1 by omega)).trans (gate_period k t)) 3) (f := E)
    exact fun b hb hd' => trit_octave (by omega) hd' hp hn
  have hchange : ∑ x ∈ zone k t, weight B k k x ≤
      (∑ x ∈ zone k t, weight B k n x) + ∑ x ∈ zone k t, E x := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [add_comm, ← sub_le_iff_le_add, weight, weight, ← sub_mul]
    unfold E
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg x)
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (shade_nn B k x)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (shade_le B k x))
  refine hchange.trans ((add_le_add (hz.trans (add_le_add_left (hf.trans
    (mul_le_mul_of_nonneg_left (add_le_add_left hc _) (Nat.cast_nonneg h))) _)) hz').trans ?_)
  unfold h span n
  push_cast
  exact account (by exact_mod_cast big)

end CollatzLocal.Power
end
