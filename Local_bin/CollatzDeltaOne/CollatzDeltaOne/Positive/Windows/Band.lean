import CollatzDeltaOne.Positive.Windows.Origins
import CollatzDeltaOne.Positive.TowardOne.Combine
import CollatzDeltaOne.Positive.Trimmed.Optimized.CrossEarly

/-! Use the four-lift argument on the regular band at 199/250.
The smaller loss per step (5^9) pays for a window of 96 pairs.
The origin spacing is chosen to keep 5600 * 5922 below 2^25. -/

noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Band
open CollatzDeltaOne.Positive.TowardOne.Fan
open CollatzDeltaOne.Positive.TowardOne
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open CollatzDeltaOne.Positive.TowardOne.Window
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500
open CollatzDeltaOne.Positive.Effective

private def allowance : ℝ := 1 / (200 * 5^9)

private theorem early_small {i : ℕ} (hi : 2^403 ≤ i) :
    earlyCost i (i/33163200) ≤ allowance := by
  let L := i/33163200
  have ht : geomCut 1 (121/128) (33163200*(3/2)) allowance ≤ 2^130 := by
    unfold geomCut
    apply Nat.ceil_le.mpr
    norm_num [allowance,geom,ConditionalClosure.Reciprocal20.expConstant,Nat.factorial]
  have hl : 2^130 ≤ L := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 33163200)).mpr
    exact le_trans (by decide : (2:ℕ)^130 * 33163200 ≤ 2^155)
      ((Nat.pow_le_pow_right (by decide) (by decide : 155 ≤ 403)).trans hi)
  have he := geom_small 1 (by norm_num : (0:ℝ) < 121/128) (by norm_num)
    (by norm_num : (0:ℝ) ≤ 33163200*(3/2)) (by unfold allowance; positivity : 0 < allowance)
    L (ht.trans hl)
  have hu : (i:ℝ)+1 ≤ 33163200*((L:ℝ)+1) := by
    have hh : i < (L+1)*33163200 := (Nat.div_lt_iff_lt_mul
      (by decide : 0 < 33163200)).mp (Nat.lt_succ_self L)
    rw [mul_comm]
    exact_mod_cast (show i+1 ≤ (L+1)*33163200 from hh)
  rw [pow_one,mul_right_comm (33163200:ℝ) (3/2)] at he
  refine le_trans ?_ he
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by norm_num)) (by positivity)

set_option exponentiation.threshold 1400 in
private theorem average_small : fanCost 96 ≤ 14755 / (16000 * 5^9) := by
  norm_num [fanCost]

theorem window_length {i : ℕ} (hi : 2^403 ≤ i) :
    (2^(2*96-3))^2 ≤ i/(5600*(2*2960+1+1)) := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 5600*(2*2960+1+1))).mpr
  refine le_trans (Nat.mul_le_mul_left _
    (by decide : 5600*(2*2960+1+1) ≤ (2:ℕ)^25)) ?_
  rw [← pow_mul,← pow_add]
  exact hi

private theorem few {i n h t j : ℕ} {z : Res h}
    (hi : 2^403 ≤ i) (hn : n = 199*i/250)
    (hz : z * 3^h ≠ 0) (hij : i+j=h) (ht : 2*n+2 ≤ t)
    (S : Finset (Word (2*n))) (hw : ∀ w ∈ S, wt w ≤ i)
    (hs : ∀ w ∈ S, lowCount h z t j pairRho w < 2960) :
    (∑ w ∈ S, prodDamp h z t j w) ≤ 989 / (1000 * 5^9) * 4^n := by
  have hmin : 2^25 ≤ i :=
    (Nat.pow_le_pow_right (by decide) (by decide : 25 ≤ 403)).trans hi
  have hk : (16/15) * (earlyCost i (i/33163200) + fanCost 96) ≤ 989 / (1000 * 5^9) := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (early_small hi) average_small)
      (by positivity)) ?_
    norm_num [allowance]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (by positivity : (0:ℝ) ≤ 4^n))
  rw [mul_assoc]
  have hfit : 94752*(i/33163200) + 23*(i+1)/29 + (96+1) ≤ n := by omega
  have hwid := window_length hi
  refine Origins.branches (r := i) (M := 2960) (g := 96) hfit
    ((show 1 ≤ (2^(2*96-3):ℕ)^2 from Nat.succ_le_of_lt (by positivity)).trans hwid) S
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
    refine origin (r := i) (g := 96) (by decide) hwid T
      (fun w => red z t j (pc w)) (fun w => phaseCarry z t j (pc w))
      (fun _ _ _ he => red_history z t j he)
      (fun w _ => red_chain z hij (pc w) ht)
      (fun w _ => red_centered z hij t (pc w) n) ?_ hu he _
      (fun w _ => prodDamp_le_one h z t j w) (fun w _ _ hv => prod_window z hij t w hv)
    intro w hmem a ha
    exact red_nonzero (n := n) (c := pc w) hz hij t
      (by rw [sum_pc,ones_eq_wt]; exact hw w (hT hmem)) ha

theorem attenuation :
    ∀ i n h : ℕ, 2^403 ≤ i → n = 199*i/250 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        (5:ℝ)^9 * (∑ w ∈ S, prodDamp h z t j w) ≤ (99/100)*4^n := by
  intro i n h hi hn z hz t j hij ht S hw
  let p := fun w : Word (2*n) => lowCount h z t j pairRho w < 2960
  let F := fun w : Word (2*n) => prodDamp h z t j w
  let U := S.filter p
  have ha : (∑ w ∈ S.filter (fun w => ¬ p w), F w) ≤ 4^n * (1 / (1000 * 5^9)) :=
    (sum_prodDamp_many h z t j n 2960 pairRho_nonneg pairRho_lt_one.le _
      (fun _ h' => le_of_not_gt (mem_filter.mp h').2)).trans
        (mul_le_mul_of_nonneg_left (Trimmed.Optimized.quota.trans (by norm_num)) (by positivity))
  have hf : (∑ w ∈ U, F w) ≤ 989 / (1000 * 5^9) * 4^n :=
    few hi hn hz hij ht U (fun w h' => hw w (mem_filter.mp h').1)
      (fun _ h' => (mem_filter.mp h').2)
  change (5:ℝ)^9 * (∑ w ∈ S, F w) ≤ _
  rw [← sum_filter_add_sum_filter_not S p F]
  refine (mul_le_mul_of_nonneg_left (add_le_add hf ha)
    (by positivity : (0:ℝ) ≤ 5^9)).trans_eq ?_
  ring

end CollatzDeltaOne.Positive.Windows.Band
end
