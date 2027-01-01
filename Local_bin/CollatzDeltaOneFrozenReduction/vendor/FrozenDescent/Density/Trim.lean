/- Adapted from Level.Descent.Density.Trim by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Climb

/-! For changing precision, the high trits cost a summable error. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset
variable {a m n : ℕ}

private theorem window_diff (F : ℕ → Prop) (ha : 0 < a) (hm : m ≤ n) (hd : 3 ^ n ∣ a)
    {S : Finset ℕ} (hS : S ⊆ Ico (2*a) (6*a)) :
    |(∑ x ∈ S, ticket F n x) - ∑ x ∈ S, ticket F m x| ≤ 2 * dist hm := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ x ∈ S, |rho n x - rho m x| / (2 * (a:ℝ)) := by
      refine sum_le_sum fun x hx => ?_
      unfold ticket
      split
      · rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg x : (0:ℝ) ≤ x)]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (by exact_mod_cast (mem_Ico.mp (hS hx)).1)
      · rw [sub_self,abs_zero]
        positivity
    _ ≤ ∑ x ∈ Ico (2*a) (6*a), |rho n x - rho m x| / (2 * (a:ℝ)) :=
      sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity
    _ = _ := by
      rw [← sum_div,dist_sum hm (by omega) (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hd _)]
      push_cast
      field_simp
      <;> ring

theorem net_diff (F : ℕ → Prop) (ha : 0 < a) (hm : m ≤ n) (hd : 3 ^ n ∣ a) :
    |net F a n - net F a m| ≤ 4 * dist hm := by
  have he : |partE F n (3*a) (6*a) - partE F m (3*a) (6*a)| ≤ 2 * dist hm := by
    refine window_diff F ha hm hd fun x hx => ?_
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hx).1
    exact mem_Ico.mpr ⟨by omega,h2⟩
  have ho : |partO F n (2*a) (3*a) - partO F m (2*a) (3*a)| ≤ 2 * dist hm := by
    refine window_diff F ha hm hd fun x hx => ?_
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hx).1
    exact mem_Ico.mpr ⟨h1,by omega⟩
  rw [abs_le,net,net]
  constructor <;> linarith only [abs_le.mp he,abs_le.mp ho]

private theorem pair_step (F : ℕ → Prop) (ha : 0 < a) (hm : 92000 ≤ m)
    (hd : 3 ^ (m+1) ∣ a) :
    |net F a (m+1) - net F a m| + 376000 / ((m:ℝ)+1) ≤ 376000 / m := by
  have h := net_diff F ha (Nat.le_succ m) hd
  have h1 := distance_bound (hm.trans (Nat.le_succ m)) (Nat.le_succ m) (by omega)
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hi : 4 * (94000 / ((m:ℝ)+1)^2) + 376000 / ((m:ℝ)+1) ≤ 376000 / m := by
    field_simp
    nlinarith
  rw [Nat.cast_succ] at h1
  linarith only [h,h1,hi]

theorem trim_net (F : ℕ → Prop) (ha : 0 < a) (hm : 92000 ≤ m) (h : m ≤ n)
    (hd : 3 ^ n ∣ a) :
    |net F a n - net F a m| ≤ 376000 / m := by
  suffices |net F a n - net F a m| + 376000 / n ≤ 376000 / m from
    le_trans (le_add_of_nonneg_right (by positivity)) this
  induction n,h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hs := pair_step F ha (hm.trans hj) hd
    rw [Nat.cast_succ]
    linarith only [hs, ih ((pow_dvd_pow 3 (Nat.le_succ j)).trans hd),
      abs_sub_le (net F a (j+1)) (net F a j) (net F a m)]

end CollatzLocal.Descent
end
