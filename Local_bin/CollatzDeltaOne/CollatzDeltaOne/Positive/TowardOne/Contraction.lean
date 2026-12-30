import CollatzDeltaOne.Positive.TowardOne.Combine
import CollatzDeltaOne.Positive.TowardOne.Narrow

noncomputable section
namespace CollatzDeltaOne.Positive.TowardOne.Fan
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open CollatzDeltaOne.Positive.TowardOne.Window
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open CollatzDeltaOne.Positive.Effective

private def allowance : ℝ := 1 / (1000 * (51/10)^10)

private theorem early_small {i : ℕ} (hi : 2^452 ≤ i) :
    earlyCost i (i/2368800) ≤ allowance := by
  let L := i/2368800
  have ht : geomCut 1 (121/128) (2368800*(3/2)) allowance ≤ 2^130 := by
    unfold geomCut
    apply Nat.ceil_le.mpr
    norm_num [allowance,geom,ConditionalClosure.Reciprocal20.expConstant,Nat.factorial]
  have hl : 2^130 ≤ L := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2368800)).mpr
    exact le_trans (by decide : (2:ℕ)^130 * 2368800 ≤ 2^152)
      ((Nat.pow_le_pow_right (by decide) (by decide : 152 ≤ 452)).trans hi)
  have he := geom_small 1 (by norm_num : (0:ℝ) < 121/128) (by norm_num)
    (by norm_num : (0:ℝ) ≤ 2368800*(3/2)) (by unfold allowance; positivity : 0 < allowance)
    L (ht.trans hl)
  have hu : (i:ℝ)+1 ≤ 2368800*((L:ℝ)+1) := by
    have hh : i < (L+1)*2368800 := (Nat.div_lt_iff_lt_mul
      (by decide : 0 < 2368800)).mp (Nat.lt_succ_self L)
    rw [mul_comm]
    exact_mod_cast (show i+1 ≤ (L+1)*2368800 from hh)
  rw [pow_one,mul_right_comm (2368800:ℝ) (3/2)] at he
  refine le_trans ?_ he
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by norm_num)) (by positivity)

set_option exponentiation.threshold 1400 in
private theorem average_small : fanCost 109 ≤ 489 / (1000 * (51/10)^10) := by
  norm_num [fanCost]

theorem window_length {i : ℕ} (hi : 2^452 ≤ i) :
    (2^(2*109-3))^2 ≤ i/(400*(2*2960+1+1)) := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 400*(2*2960+1+1))).mpr
  refine le_trans (Nat.mul_le_mul_left _
    (by decide : 400*(2*2960+1+1) ≤ (2:ℕ)^22)) ?_
  rw [← pow_mul,← pow_add]
  exact hi

private theorem few {i n h t j : ℕ} {z : Res h}
    (hi : 2^452 ≤ i) (hn : n = 4*i/5)
    (hz : z * 3^h ≠ 0) (hij : i+j=h) (ht : 2*n+2 ≤ t)
    (S : Finset (Word (2*n))) (hw : ∀ w ∈ S, wt w ≤ i)
    (hs : ∀ w ∈ S, lowCount h z t j pairRho w < 2960) :
    (∑ w ∈ S, prodDamp h z t j w) ≤ 98 / (100 * (51/10)^10) * 4^n := by
  have hmin : 1000*(109+2) ≤ i :=
    (show 1000*(109+2) ≤ (2:ℕ)^22 by decide).trans
      ((Nat.pow_le_pow_right (by decide) (by decide : 22 ≤ 452)).trans hi)
  have hk : 2 * (earlyCost i (i/2368800) + fanCost 109) ≤ 98 / (100 * (51/10)^10) := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (early_small hi) average_small)
      (by positivity)) ?_
    norm_num [allowance]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (by positivity : (0:ℝ) ≤ 4^n))
  rw [mul_assoc]
  have hfit : 11844*(i/2368800) + 23*(i+1)/29 + (109+1) ≤ n := by omega
  have hwid := window_length hi
  refine branches (r := i) (M := 2960) (g := 109) hfit
    ((show 1 ≤ (2^(2*109-3):ℕ)^2 from Nat.succ_le_of_lt (by positivity)).trans hwid) S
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
    refine origin (r := i) (g := 109) (by decide) hwid T
      (fun w => red z t j (pc w)) (fun w => phaseCarry z t j (pc w))
      (fun _ _ _ he => red_history z t j he)
      (fun w _ => red_chain z hij (pc w) ht)
      (fun w _ => red_centered z hij t (pc w) n) ?_ hu he _
      (fun w _ => prodDamp_le_one h z t j w) (fun w _ _ hv => prod_window z hij t w hv)
    intro w hmem a ha
    exact red_nonzero (n := n) (c := pc w) hz hij t
      (by rw [sum_pc,ones_eq_wt]; exact hw w (hT hmem)) ha

theorem attenuation :
    ∀ i n h : ℕ, 2^452 ≤ i → n = 4*i/5 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        (51/10:ℝ)^10 * (∑ w ∈ S, prodDamp h z t j w) ≤ 4^n * (99/100) := by
  intro i n h hi hn z hz t j hij ht S hw
  let p := fun w : Word (2*n) => lowCount h z t j pairRho w < 2960
  let F := fun w : Word (2*n) => prodDamp h z t j w
  let U := S.filter p
  have ha : (∑ w ∈ S.filter (fun w => ¬ p w), F w) ≤ 4^n * (1 / (100 * (51/10)^10)) :=
    (sum_prodDamp_many h z t j n 2960 pairRho_nonneg pairRho_lt_one.le _
      (fun _ h' => le_of_not_gt (mem_filter.mp h').2)).trans
        (mul_le_mul_of_nonneg_left (Trimmed.Optimized.quota.trans (by norm_num)) (by positivity))
  have hf : (∑ w ∈ U, F w) ≤ 98 / (100 * (51/10)^10) * 4^n :=
    few hi hn hz hij ht U (fun w h' => hw w (mem_filter.mp h').1)
      (fun _ h' => (mem_filter.mp h').2)
  change (51/10:ℝ)^10 * (∑ w ∈ S, F w) ≤ _
  rw [← sum_filter_add_sum_filter_not S p F]
  refine (mul_le_mul_of_nonneg_left (add_le_add hf ha)
    (by positivity : (0:ℝ) ≤ (51/10)^10)).trans_eq ?_
  ring

end CollatzDeltaOne.Positive.TowardOne.Fan
end
