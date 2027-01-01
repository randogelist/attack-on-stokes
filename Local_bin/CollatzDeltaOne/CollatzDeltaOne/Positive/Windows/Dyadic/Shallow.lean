import CollatzDeltaOne.Positive.Windows.Quadratic.Moments

/-! A shallow initial phase forces a contraction before the short window ends. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Dyadic

open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem shallow_one {i h t j n : ℕ} {z : Res h}
    (hz : z * 3^h ≠ 0) (hij : i+j=h) (ht : 2*(n+1)+2 ≤ t)
    (hlt : depth (red z t j (fun _ => 0) 0) < n)
    (w : Word (2*(n+1))) : 1 ≤ lowCount h z t j pairRho w := by
  have hc := red_chain (n := n+1) z hij (pc w) ht
  have hcard : 1 ≤ (large (3^(i+1)) (red z t j (pc w)) (n+1)).card := by
    by_contra hnone
    have small (a : ℕ) (ha : a ≤ n) :
        14 * |red z t j (pc w) a| < (3:ℤ)^(i+1) := by
      by_contra! hbig
      apply hnone
      exact Finset.card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_range.mpr (by omega), hbig⟩⟩
    have hm : ∀ a < n, phaseCarry z t j (pc w) a = 0 := by
      intro a ha
      exact small_zero (by positivity : 0 < (3:ℤ)^(i+1)) (fun b _ => pc_le_two w b)
        hc a (by omega) (small a ha.le) (small (a+1) ha)
    have hd := (zero_run (hc.take (Nat.le_succ n)) hm).1
    have hne := red_nonzero (n := 0) (c := pc w) (k := 0) hz hij t (by simp) le_rfl
    have hb := red_centered z hij t (pc w) 0 0 le_rfl
    have hx := ((depth_spec hne hb).2.2.2 n).mp hd
    have he : red z t j (pc w) 0 = red z t j (fun _ => 0) 0 :=
      red_history z t j (by intro a ha; omega)
    rw [he] at hx
    exact (not_le_of_gt hlt) hx
  refine (hcard.trans (red_large z hij t (pc w) (n+1))).trans ?_
  unfold lowCount
  apply Finset.card_le_card
  intro a ha
  obtain ⟨ha, hnorm⟩ := Finset.mem_filter.mp ha
  refine Finset.mem_filter.mpr ⟨ha, ?_⟩
  simpa only [pairPhase, sum_pc, phaseAt] using hnorm

private theorem shallow_rho : (1+pairRho)/2 ≤ (99:ℝ)/100 := by
  have ht : (111961:ℝ)/1000000 ≤ Real.sin (π/28) := by
    refine le_trans ?_ (Real.sin_ge_sub_cube (show 0 ≤ π/28 by positivity))
    have hc : (π/28)^3 ≤ (11221/100000:ℝ)^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_d4]) _
    linarith only [hc, Real.pi_gt_d6]
  unfold pairRho
  rw [show π/14 = 2*(π/28) by ring, Real.cos_two_mul_eq_one_sub]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 111961/1000000) ht 2]

private theorem shallow_weight {k i s : ℕ} (hk : k ≤ 64)
    (hi : 2^40 ≤ i) (hs : s ≤ 2*(i/2048+1)) :
    (Eighth.root ((i:ℝ)+1))^k ≤
      (1009/1000) * (Eighth.root (((i-s:ℕ):ℝ)+1))^k := by
  have he : (i:ℝ)+1 ≤ (1001/1000) * (((i-s:ℕ):ℝ)+1) := by
    have hc : 1000*((i:ℝ)+1) ≤ 1001*(((i-s:ℕ):ℝ)+1) := by
      exact_mod_cast (show 1000*(i+1) ≤ 1001*(i-s+1) by omega)
    linarith only [hc]
  have hp : ((1001:ℝ)/1000)^k ≤ ((1009:ℝ)/1000)^8 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1001/1000) hk).trans (by norm_num)
  apply (pow_le_pow_iff_left₀ (pow_nonneg (Eighth.root_nonneg _) _)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 1009/1000) (pow_nonneg (Eighth.root_nonneg _) _))
    (by decide : (8:ℕ) ≠ 0)).mp
  rw [mul_pow, Eighth.eighth_pow (by positivity), Eighth.eighth_pow (by positivity)]
  refine (pow_le_pow_left₀ (by positivity) he k).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hp (by positivity)

theorem shallow {i h t j k : ℕ} {C : ℝ} {z : Res h}
    (hz : z * 3^h ≠ 0) (hk : k ≤ 64) (hi : 2^40 ≤ i) (hij : i+j=h)
    (ht : 2*(i/2048+1)+2 ≤ t) (hC : 0 ≤ C)
    (hlt : depth (red z t j (fun _ => 0) 0) < i/2048)
    (ih : ∀ a < t, ∀ b c : ℕ, b+c=h →
      (Eighth.root ((b:ℝ)+1))^k * coeff h z a b c ≤ C) :
    (Eighth.root ((i:ℝ)+1))^k * coeff h z t i j ≤ C := by
  let n := i/2048+1
  let a := t-2*n
  have ha : a+2*n=t := Nat.sub_add_cancel (by omega)
  have hat : a < t := by omega
  have hd := sum_prodDamp_many h z t j n 1 pairRho_nonneg pairRho_lt_one.le univ
    (fun w _ => shallow_one hz hij ht hlt w)
  rw [pow_one] at hd
  have hs : (∑ w : Word (2*n), prodDamp h z t j w) ≤ 4^n * (99/100:ℝ) :=
    hd.trans (mul_le_mul_of_nonneg_left shallow_rho (by positivity))
  have hc := coeff_paths h z a i j n
  rw [ha] at hc
  have hA : 0 ≤ (Eighth.root ((i:ℝ)+1))^k := pow_nonneg (Eighth.root_nonneg _) _
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 4^n)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hc hA).trans ?_
  calc
    _ ≤ (∑ w : Word (2*n), prodDamp h z t j w) * (1009/1000*C) := by
      rw [mul_sum, sum_mul]
      refine sum_le_sum ?_
      intro w _
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (prodDamp_nonneg h z t j w)
      have hw : wt w ≤ 2*(i/2048+1) := wt_le w
      refine (mul_le_mul_of_nonneg_right (shallow_weight hk hi hw)
        (coeff_nonneg h z a (i-wt w) (j+wt w))).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih a hat (i-wt w) (j+wt w) (by omega)) (by norm_num)
    _ ≤ 4^n * (99/100) * (1009/1000*C) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ C * 4^n := by
      linarith only [mul_nonneg hC (by positivity : (0:ℝ) ≤ 4^n)]

end CollatzDeltaOne.Positive.Windows.Dyadic
end
