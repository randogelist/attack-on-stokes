import CollatzDeltaOne.Positive.Cubic.Spine.Loss

/-! Compare two successive averages. First extend the free suffix,
then impose exactly one additional barrier test. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Cubic
open Filter Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem full_period {m q : ℕ} (h : m ≤ q) (y : ℕ) :
    full m (y % 3^q) = full m y := by
  unfold full
  refine sum_congr rfl ?_
  intro w _
  have h0 : y % 3^q ≡ y [MOD 3^q] := Nat.mod_mod _ _
  have hx : y % 3^q ≡ y [MOD 3^wt w] :=
    Nat.ModEq.of_dvd (pow_dvd_pow 3 ((wt_le w).trans h)) h0
  have ht : 2^m * (y % 3^q) % 3^wt w = 2^m * y % 3^wt w := hx.mul_left _
  have he : legal w (y % 3^q) ↔ legal w y := by
    unfold legal
    rw [ht]
  by_cases hw : legal w y
  · rw [if_pos (he.mpr hw), if_pos hw]
  · rw [if_neg (mt he.mp hw), if_neg hw]

private theorem free_step {n m y : ℕ} (hy : 0 < y) (hq : 20*(m+1) ≤ n) :
    trimmed n m y - trimmed n (m+1) y ≤ 9 * 3^32 * ((n:ℝ)+1) * deviation m := by
  let f (z : ℕ) := full m z - full (m+1) z
  have hp (z : ℕ) : f (z % 3^(m+1)) = f z := by
    unfold f
    rw [full_period (Nat.le_succ m), full_period (le_refl (m+1))]
  have hd : (fun z => |f z|) = (fun z => |jointStep m z|) := by
    funext z
    unfold f
    rw [← full_step, abs_sub_comm]
  have hb := K_bound hy hq f hp
  rw [hd] at hb
  rw [trimmed_eq n m y hy, trimmed_eq n (m+1) y hy]
  refine le_trans (le_of_eq ?_) hb
  simp only [K, f, mul_sub, sum_sub_distrib]

private theorem two_drops {x y z a b : ℝ} (h : x-y ≤ a) (k : y-z ≤ b) :
    x-z ≤ a+b := by
  have hsum := add_le_add h k
  rw [sub_add_sub_cancel] at hsum
  exact hsum

private theorem free_change {n m j y : ℕ} (hy : 0 < y) (hq : 20*(m+2) ≤ n)
    (hj : j = m ∨ j = m+1) :
    trimmed n m y - trimmed n (1+j) y ≤
      9 * 3^32 * ((n:ℝ)+1) * (deviation m + deviation (m+1)) := by
  have h₀ := free_step (m := m) (n := n) hy (by omega)
  rw [Nat.add_comm 1 j, mul_add _ (deviation m)]
  rcases hj with h | h
  · subst j
    have hd : 0 ≤ deviation (m+1) := by
      unfold deviation cylMean
      exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    exact h₀.trans (le_add_of_nonneg_right (by positivity))
  · subst j
    have h₁ := free_step (m := m+1) (n := n) hy hq
    exact two_drops h₀ h₁

private theorem positive_step {n y : ℕ} (hn : 160 ≤ n) (hy : 0 < y) :
    G n y - G (n+1) y ≤ allowance n := by
  let m := n / 80
  let j := (n+1)/80
  let a := n - m
  have h₁ := free_change (n := n) (m := m) (j := j) hy
    (by unfold m; omega) (by unfold j m; omega)
  have he : a+m = n := by unfold a m; omega
  have h₂ := loss_bound a m j y hy
  rw [he] at h₂
  have hq : 20 * (m+1+j) ≤ a := by unfold a j m; omega
  have h₃ := K_bound hy hq (high (m+1) j) (high_period (m+1) j)
  have h₄ : K a (high (m+1) j) y ≤ 9 * 3^32 * ((n:ℝ)+1) * (199/200:ℝ)^(m+1) := by
    refine h₃.trans ?_
    have ha : (a:ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le n m)
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (add_le_add ha le_rfl) (by positivity))
      (high_mean _ _) (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
      (by positivity)
  change trimmed n m y - trimmed (n+1) j y ≤
    9 * 3^32 * ((n:ℝ)+1) * (deviation m + deviation (m+1) + (199/200:ℝ)^(m+1))
  rw [mul_add _ (deviation m + deviation (m+1))]
  exact two_drops h₁ (h₂.trans h₄)

theorem smoothing : Smoothing := by
  unfold Smoothing
  filter_upwards [eventually_ge_atTop (160:ℕ)] with n hn
  intro y
  let z := y + 3^(clock n + clock (n+1))
  have hz : 0 < z := by unfold z; positivity
  have ha : z % 3^(clock n) = y % 3^(clock n) := by
    unfold z
    rw [pow_add, Nat.add_mul_mod_self_left]
  have hb : z % 3^(clock (n+1)) = y % 3^(clock (n+1)) := by
    unfold z
    rw [pow_add, Nat.add_mul_mod_self_right]
  rw [G_period n y z ha, G_period (n+1) y z hb]
  exact positive_step hn hz

end CollatzDeltaOne.Positive.Cubic
end
