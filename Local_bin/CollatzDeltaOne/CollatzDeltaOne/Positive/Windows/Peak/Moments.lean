import CollatzDeltaOne.Positive.Windows.Staged
import CollatzDeltaOne.Positive.Windows.Peak.Spacing
import CollatzDeltaOne.Positive.Windows.Peak.Origins

/-!
For moments through order eight, 1600 damped pairs suffice. This leaves
room for fourteen groups of origins. The factor 14/13 permits a larger
average cost for each window. Choose the integer K in the single-peak
bound separately at each order.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Peak
open CollatzDeltaOne.Positive.Trimmed.Optimized.Cross
open CollatzDeltaOne.Positive.Trimmed.Optimized
open Filter Topology
open CollatzDeltaOne.Positive.TowardOne.Fan
open CollatzDeltaOne.Positive.TowardOne
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open CollatzDeltaOne.Positive.TowardOne.Window
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000
open CollatzDeltaOne.Positive.Effective

open CollatzDeltaOne.Positive.Windows.Staged (Bound raise_order atom_below early_small)

private theorem quota_eight : ((1+pairRho)/2)^1600 ≤ 1 / (1000 * (5:ℝ)^8) := by
  have ht : (111961:ℝ)/1000000 ≤ Real.sin (π/28) := by
    refine le_trans ?_ (Real.sin_ge_sub_cube (show 0 ≤ π/28 by positivity))
    have hc : (π/28)^3 ≤ (11221/100000:ℝ)^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_d4]) _
    linarith only [hc, Real.pi_gt_d6]
  have hs : (1+pairRho)/2 ≤ (987465:ℝ)/1000000 := by
    unfold pairRho
    rw [show π/14 = 2*(π/28) by ring, Real.cos_two_mul_eq_one_sub]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 111961/1000000) ht 2]
  have hp : (0:ℝ) ≤ (1+pairRho)/2 := by linarith only [pairRho_nonneg]
  have h40 : ((1+pairRho)/2)^40 ≤ (603766:ℝ)/1000000 :=
    (pow_le_pow_left₀ hp hs 40).trans (by norm_num)
  calc
    ((1+pairRho)/2)^1600 = (((1+pairRho)/2)^40)^40 :=
      pow_mul ((1+pairRho)/2) 40 40
    _ ≤ ((603766:ℝ)/1000000)^40 := pow_le_pow_left₀ (pow_nonneg hp 40) h40 40
    _ ≤ 1 / (1000 * (5:ℝ)^8) := by norm_num

private theorem few {k g m : ℕ} {A B : ℝ} (hk : k ≤ 8) (hg : 2 ≤ g) (htop : g ≤ 109)
    (hm : 73 ≤ m) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (win : ∀ i : ℕ, 2^m ≤ i → MiddleEstimate g (i/16581600) A B)
    (early : ∀ i : ℕ, 2^m ≤ i → earlyCost i (i/16581600) ≤ 1 / (1000 * 5^k))
    (avg : averageCost g A B ≤ 917 / (1000 * 5^k))
    {i n h t j : ℕ} {z : Res h}
    (hi : 2^m ≤ i) (hn : n = 199*i/250)
    (hz : z * 3^h ≠ 0) (hij : i+j=h) (ht : 2*n+2 ≤ t)
    (S : Finset (Word (2*n))) (hw : ∀ w ∈ S, wt w ≤ i)
    (hs : ∀ w ∈ S, lowCount h z t j pairRho w < 1600) :
    (∑ w ∈ S, prodDamp h z t j w) ≤ 989 / (1000 * 5^k) * 4^n := by
  have hmin : 2^73 ≤ i := (Nat.pow_le_pow_right (by decide) hm).trans hi
  have he := early i hi
  have hsum : (14/13) * (earlyCost i (i/16581600) + averageCost g A B) ≤ 989 / (1000 * 5^k) := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add he avg)
      (by positivity)) ?_
    have hp : (0:ℝ) < 5^k := by positivity
    field_simp <;> norm_num <;> ring_nf
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (by positivity : (0:ℝ) ≤ 4^n))
  rw [mul_assoc]
  have hfit : 44828*(i/16581600) + 23*(i+1)/29 + (g+1) ≤ n := by omega
  have hL : 1 ≤ i/16581600 := by omega
  refine Peak.Origins.branches (r := i) (M := 1600) (g := g) hfit hL S
    (fun w => red z t j (pc w)) (fun w => phaseCarry z t j (pc w))
    (fun w _ => red_chain z hij (pc w) ht)
    (fun w _ => red_centered z hij t (pc w) n) ?_ ?_
    (fun w => prodDamp h z t j w) (fun w _ => prodDamp_nonneg h z t j w) ?_
  · intro w hmem u hu
    exact red_nonzero (n := n) (c := pc w) hz hij t
      (by rw [sum_pc,ones_eq_wt]; exact hw w hmem) hu
  · intro w hmem
    refine (red_large z hij t (pc w) n).trans (le_trans ?_ (hs w hmem).le)
    unfold lowCount
    apply Finset.card_le_card
    intro k hk
    obtain ⟨hk, hnorm⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨hk, ?_⟩
    simpa only [pairPhase, sum_pc, phaseAt] using hnorm
  · intro u hu T hT he
    refine origin_from (r := i) (g := g) hg (win i hi) hA hB T
      (fun w => red z t j (pc w)) (fun w => phaseCarry z t j (pc w))
      (fun _ _ _ he => red_history z t j he)
      (fun w _ => red_chain z hij (pc w) ht)
      (fun w _ => red_centered z hij t (pc w) n) ?_ hu he _
      (fun w _ => prodDamp_le_one h z t j w) (fun w _ _ hv => prod_window z hij t w hv)
    intro w hmem a ha
    exact red_nonzero (n := n) (c := pc w) hz hij t
      (by rw [sum_pc,ones_eq_wt]; exact hw w (hT hmem)) ha

theorem attenuation_from {k g m : ℕ} {A B : ℝ} (hk : k ≤ 8) (hg : 2 ≤ g) (htop : g ≤ 109)
    (hm : 73 ≤ m) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (win : ∀ i : ℕ, 2^m ≤ i → MiddleEstimate g (i/16581600) A B)
    (early : ∀ i : ℕ, 2^m ≤ i → earlyCost i (i/16581600) ≤ 1 / (1000 * 5^k))
    (avg : averageCost g A B ≤ 917 / (1000 * 5^k)) :
    ∀ i n h : ℕ, 2^m ≤ i → n = 199*i/250 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        (5:ℝ)^k * (∑ w ∈ S, prodDamp h z t j w) ≤ (99/100)*4^n := by
  intro i n h hi hn z hz t j hij ht S hw
  let p := fun w : Word (2*n) => lowCount h z t j pairRho w < 1600
  let F := fun w : Word (2*n) => prodDamp h z t j w
  let U := S.filter p
  have hq : (1:ℝ) / (1000 * 5^8) ≤ 1 / (1000 * 5^k) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) (by norm_num))
  have ha : (∑ w ∈ S.filter (fun w => ¬ p w), F w) ≤ 4^n * (1 / (1000 * 5^k)) :=
    (sum_prodDamp_many h z t j n 1600 pairRho_nonneg pairRho_lt_one.le _
      (fun _ h' => le_of_not_gt (mem_filter.mp h').2)).trans
        (mul_le_mul_of_nonneg_left (quota_eight.trans hq) (by positivity))
  have hf : (∑ w ∈ U, F w) ≤ 989 / (1000 * 5^k) * 4^n :=
    few hk hg htop hm hA hB win early avg hi hn hz hij ht U (fun w h' => hw w (mem_filter.mp h').1)
      (fun _ h' => (mem_filter.mp h').2)
  change (5:ℝ)^k * (∑ w ∈ S, F w) ≤ _
  rw [← sum_filter_add_sum_filter_not S p F]
  refine (mul_le_mul_of_nonneg_left (add_le_add hf ha)
    (by positivity : (0:ℝ) ≤ 5^k)).trans_eq ?_
  have hp : (0:ℝ) < 5^k := by positivity
  field_simp <;> ring

/- The first stage needs only a 2^49 lower bound for the early-exit length. -/
private def firstAllowance : ℝ := 1 / (1000 * 5^1)

private theorem first_early {i : ℕ} (hi : 2^73 ≤ i) :
    earlyCost i (i/16581600) ≤ firstAllowance := by
  let L := i/16581600
  have ht : geomCut 1 (121/128) (16581600*(3/2)) firstAllowance ≤ 2^49 := by
    unfold geomCut
    apply Nat.ceil_le.mpr
    norm_num [firstAllowance,geom,ConditionalClosure.Reciprocal20.expConstant,Nat.factorial]
  have hl : 2^49 ≤ L := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 16581600)).mpr
    exact le_trans (by decide : (2:ℕ)^49 * 16581600 ≤ 2^73)
      hi
  have he := geom_small 1 (by norm_num : (0:ℝ) < 121/128) (by norm_num)
    (by norm_num : (0:ℝ) ≤ 16581600*(3/2)) (by unfold firstAllowance; positivity : 0 < firstAllowance)
    L (ht.trans hl)
  have hu : (i:ℝ)+1 ≤ 16581600*((L:ℝ)+1) := by
    have hh : i < (L+1)*16581600 := (Nat.div_lt_iff_lt_mul
      (by decide : 0 < 16581600)).mp (Nat.lt_succ_self L)
    rw [mul_comm]
    exact_mod_cast (show i+1 ≤ (L+1)*16581600 from hh)
  rw [pow_one,mul_right_comm (16581600:ℝ) (3/2)] at he
  refine le_trans ?_ he
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by norm_num)) (by positivity)

theorem attenuation {k g m K : ℕ} (hK : 0 < K) (hk : k ≤ 8) (hg : 2 ≤ g) (htop : g ≤ 109)
    (hm : 73 ≤ m ∧ (k = 1 ∨ 94 ≤ m))
    (hlen : (K*(2*2^(2*g-3)))^2 ≤ 3*(2^m/16581600))
    (avg : peakCost g K ≤ 917 / (1000 * 5^k)) :
    ∀ i n h : ℕ, 2^m ≤ i → n = 199*i/250 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        (5:ℝ)^k * (∑ w ∈ S, prodDamp h z t j w) ≤ (99/100)*4^n := by
  refine attenuation_from (A := ((K:ℝ)+1) / ((K:ℝ) * ((2^(2*g-3):ℕ):ℝ))) (B := 2)
    hk hg htop hm.1 (by positivity) (by norm_num) ?_ ?_ avg
  · intro i hi
    exact peak_estimate hK hg (hlen.trans (Nat.mul_le_mul_left 3 (Nat.div_le_div_right hi)))
  · intro i hi
    rcases hm.2 with he | hlarge
    · subst k
      exact first_early ((Nat.pow_le_pow_right (by decide) hm.1).trans hi)
    · have hmin : 2^94 ≤ i := (Nat.pow_le_pow_right (by decide) hlarge).trans hi
      have hpow : (5:ℝ)^k ≤ 5^10 := pow_le_pow_right₀ (by norm_num) (by omega : k ≤ 10)
      exact (early_small hmin).trans (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hpow (by norm_num)))

theorem order1 : Bound 1 38 := by
  refine Cross.coeff_five_from 1 (2^74) ((2:ℝ)^38) (one_le_pow₀ (by decide)) ?_ ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · intro h z _ t i j _ hi
    simpa only [pow_one] using atom_below 37 h z t i j hi
  · exact attenuation (k := 1) (g := 12) (m := 74) (K := 6) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by norm_num [peakCost, averageCost])

theorem order2 : Bound 2 144 := by
  refine raise_order 1 38 106 order1 ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · exact attenuation (k := 2) (g := 20) (m := 106) (K := 13) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by norm_num [peakCost, averageCost])

theorem order3 : Bound 3 284 := by
  refine raise_order 2 144 140 order2 ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · exact attenuation (k := 3) (g := 29) (m := 140) (K := 6) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by norm_num [peakCost, averageCost])

theorem order4 : Bound 4 459 := by
  refine raise_order 3 284 175 order3 ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · exact attenuation (k := 4) (g := 38) (m := 175) (K := 4) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by norm_num [peakCost, averageCost])

theorem order5 : Bound 5 668 := by
  refine raise_order 4 459 209 order4 ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · exact attenuation (k := 5) (g := 46) (m := 209) (K := 8) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by norm_num [peakCost, averageCost])

theorem order6 : Bound 6 912 := by
  refine raise_order 5 668 244 order5 ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · exact attenuation (k := 6) (g := 55) (m := 244) (K := 5) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by norm_num [peakCost, averageCost])

theorem order7 : Bound 7 1190 := by
  refine raise_order 6 912 278 order6 ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · exact attenuation (k := 7) (g := 63) (m := 278) (K := 10) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by norm_num [peakCost, averageCost])

theorem order8 : Bound 8 1502 := by
  refine raise_order 7 1190 312 order7 ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · exact attenuation (k := 8) (g := 72) (m := 312) (K := 5) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by norm_num [peakCost, averageCost])

#print axioms order8
end CollatzDeltaOne.Positive.Windows.Peak
end
