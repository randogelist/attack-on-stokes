import CollatzDeltaOne.PrimeTransfer.Prices.RefinedDensity

/-!
A fall from 3/10 to below 1/4 would force a tenfold increase in
good mass on an earlier interval. The linear cap rules this out.
-/
noncomputable section
namespace CollatzDeltaOne.JointCharges.SingleDepth
open Finset CollatzUniformPrefixBound CollatzDeltaOne.Positive
open CollatzDeltaOne.Positive.Windows.ChainBound
open CollatzDeltaOne.Positive.Windows.Refined
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

def depth : ℕ := 5400000000000000000000

private theorem good_cap (m y : ℕ) (hm : 40000 ≤ m) :
    mass (good m) y ≤ 1400 * ((m:ℝ) + 1) := by
  let z := y + 3^m * (m*3^40)
  have hz : m*3^40 ≤ z := by
    exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < (3:ℕ)^m)).trans
      (Nat.le_add_left _ _)
  have he : z ≡ y [MOD 3^m] := by
    change (y + 3^m * (m*3^40)) % 3^m = y % 3^m
    rw [Nat.add_mod]
    simp
  have hs := cap_sum (p := m) (b := 0) ⟨hm, by omega⟩ hz
    (fun _ => (1:ℝ)) (fun _ => zero_le_one) (fun _ => rfl)
  have hc : mass (good m) z ≤ cap m := by
    simpa [starts, sum_filter, mass] using hs
  rw [← mass_congr (good m) he]
  refine hc.trans ?_
  unfold cap
  rw [mul_comm ((m:ℝ)+1)]
  have hu : ((min m 50 : ℕ) : ℝ) ≤ 50 := by exact_mod_cast min_le_right m 50
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [hu]

private theorem tail_small (r : ℕ) (hr : 3600000000000000000000 ≤ r) :
    estimate.tail r ≤ 1/80 := by
  have ha : 0 < (chainStart:ℝ) := Nat.cast_pos.mpr (by decide)
  have h : 2 * (chainStart:ℝ) ≤ r := by
    exact_mod_cast (show 2 * chainStart ≤ r from hr)
  change K / (3*(r:ℝ)^3) ≤ (1:ℝ)/80
  calc
    _ ≤ K / (3 * (2*(chainStart:ℝ))^3) := by
      refine div_le_div_of_nonneg_left K_nonneg (by positivity) ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 3) (by norm_num)
    _ = K / (3 * (chainStart:ℝ)^3) / 8 := by rw [div_div]; ring
    _ ≤ _ := by linarith only [reserve_bound]

private theorem retreat {t n y : ℕ} (ht : 3600000000000000000000 ≤ t)
    (htn : t ≤ n) (hv : 3/10 ≤ value t y) (hn : value n y < 1/4) :
    ∃ m : ℕ, t - t/100 ≤ m ∧ m < t ∧ 10 * value t y < mass (good m) y := by
  obtain ⟨r, hr, hmax⟩ := exists_max_image (Icc t n) (fun j => value j y)
    ⟨t, mem_Icc.mpr ⟨le_rfl, htn⟩⟩
  obtain ⟨htr, hrn⟩ := mem_Icc.mp hr
  let S := value r y
  have hs : value t y ≤ S := hmax t (mem_Icc.mpr ⟨le_rfl, htn⟩)
  have hs' : 3/10 ≤ S := hv.trans hs
  have hc : 0 ≤ 10*S + 1 := by linarith only [hs']
  have hstart : estimate.start ≤ r :=
    (by decide : estimate.start ≤ 3600000000000000000000).trans (ht.trans htr)
  by_contra! h
  have pay (j : ℕ) (hj : r ≤ j) (hjn : j ≤ n) :
      value j y ≤ value (j+1) y +
        (estimate.tail j - estimate.tail (j+1)) * (10*S+1) := by
    have hj' := hstart.trans hj
    have hm : mass (good (j-j/100)) y ≤ 10*S := by
      by_cases hlow : j-j/100 < t
      · exact (h (j-j/100) (by omega) hlow).trans (by linarith only [hs])
      · have hvj : value (j-j/100) y ≤ S :=
          hmax _ (mem_Icc.mpr ⟨le_of_not_gt hlow, by omega⟩)
        exact ((value_lower _ _).trans hvj).trans (by linarith only [hs'])
    refine (estimate.rate j y hj').trans (add_le_add le_rfl ?_)
    exact (mul_le_mul_of_nonneg_left (add_le_add hm (le_refl 1))
      (estimate.nonneg j)).trans (mul_le_mul_of_nonneg_right (estimate.pay j hj') hc)
  have step (j : ℕ) (hj : r ≤ j) (hjn : j ≤ n) :
      S - estimate.tail r * (10*S+1) ≤ value j y - estimate.tail j * (10*S+1) := by
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have h := (Nat.le_succ j).trans hjn
      linarith only [ih h, pay j hj h]
  have hl := (step n hrn le_rfl).trans
    (sub_le_self _ (mul_nonneg (estimate.tail_nonneg n) hc))
  have hu := mul_le_mul_of_nonneg_right (tail_small r (ht.trans htr)) hc
  linarith only [hl, hu, hs', hn]

theorem persist {n y : ℕ} (h : 3/10 ≤ value depth y) (hn : depth ≤ n) :
    1/4 ≤ value n y := by
  by_contra! hlo
  have descend (i : ℕ) (hi : i ≤ 26) :
      ∃ t : ℕ, depth ≤ t + i*(depth/100) ∧ t ≤ depth ∧
        3/10 ≤ value t y ∧
        (i ≠ 0 → (3/10:ℝ) * 10^i ≤ mass (good t) y) := by
    induction i with
    | zero => exact ⟨depth, by simp, le_rfl, h, fun h0 => (h0 rfl).elim⟩
    | succ i ih =>
      obtain ⟨t, ht, htd, hv, hm⟩ := ih (by omega)
      have ht' : 3600000000000000000000 ≤ t := by
        unfold depth at ht
        omega
      obtain ⟨m, hmlo, hmt, hmg⟩ := retreat ht' (htd.trans hn) hv hlo
      have hb : (3/10:ℝ) * 10^i ≤ value t y := by
        by_cases hz : i = 0
        · simpa only [hz, pow_zero, mul_one] using hv
        · exact (hm hz).trans (value_lower _ _)
      refine ⟨m, ?_, hmt.le.trans htd, ?_, ?_⟩
      · unfold depth at ht htd ⊢
        omega
      · linarith only [hv, hmg, value_lower m y]
      · intro _
        rw [pow_succ]
        linarith only [hb, hmg]
  obtain ⟨m, hm, hmd, _, hg⟩ := descend 26 le_rfl
  have hlow : 40000 ≤ m := by unfold depth at hm; omega
  have hhigh : (m:ℝ) ≤ 5400000000000000000000 := by
    unfold depth at hmd
    exact_mod_cast hmd
  linarith only [hg (by decide), good_cap m y hlow, hhigh]

end CollatzDeltaOne.JointCharges.SingleDepth
end
