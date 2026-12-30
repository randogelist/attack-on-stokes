import CollatzDeltaOne.Positive.TowardOne.Short

/-!
Use the fixed phase window at moment ten. The older inner quota at
moment twelve already contributes at most 1/1600 of the moment-ten
budget. The outer threshold contributes 243/500, leaving 107/8000
for the exceptional words. Their sum is exactly 1/2.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Trimmed.Optimized.MomentTen
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open CollatzDeltaOne.Positive.Effective CollatzDeltaOne.Positive.TowardOne.Window
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

private theorem quota_outer : ((96205:ℝ)/100000)^793 ≤ 243 / (500 * (20:ℝ)^10) := by
  have h13 : ((96205:ℝ)/100000)^13 ≤ (604741:ℝ)/1000000 := by norm_num
  calc
    ((96205:ℝ)/100000)^793 = (((96205:ℝ)/100000)^13)^61 := pow_mul _ 13 61
    _ ≤ ((604741:ℝ)/1000000)^61 := pow_le_pow_left₀ (by norm_num) h13 61
    _ ≤ 243 / (500 * (20:ℝ)^10) := by norm_num

private def eps : ℝ := 107 / (16000 * 20^10 * 5922)

private theorem early_small {i : ℕ} (hi : 2^3498 ≤ i) :
    earlyCost i (i/592200) ≤ eps := by
  let L := i/592200
  have ht : geomCut 1 (121/128) (592200*(3/2)) eps ≤ 2^130 := by
    unfold geomCut
    apply Nat.ceil_le.mpr
    norm_num [eps,geom,ConditionalClosure.Reciprocal20.expConstant,Nat.factorial]
  have hl : 2^130 ≤ L := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 592200)).mpr
    exact le_trans (by decide : (2:ℕ)^130 * 592200 ≤ 2^150)
      ((Nat.pow_le_pow_right (by decide) (by decide : 150 ≤ 3498)).trans hi)
  have he := geom_small 1 (by norm_num : (0:ℝ) < 121/128) (by norm_num)
    (by norm_num : (0:ℝ) ≤ 592200*(3/2)) (by unfold eps; positivity : 0 < eps)
    L (ht.trans hl)
  have hu : (i:ℝ)+1 ≤ 592200*((L:ℝ)+1) := by
    have hh : i < (L+1)*592200 := (Nat.div_lt_iff_lt_mul
      (by decide : 0 < 592200)).mp (Nat.lt_succ_self L)
    rw [mul_comm]
    exact_mod_cast (show i+1 ≤ (L+1)*592200 from hh)
  rw [pow_one,mul_right_comm (592200:ℝ) (3/2)] at he
  refine le_trans ?_ he
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by norm_num)) (by positivity)

set_option exponentiation.threshold 4400 in
private theorem forced_small : fraction 871 793 ≤ eps := by
  norm_num [fraction,eps]

theorem window_length {i : ℕ} (hi : 2^3498 ≤ i) :
    (2^(2*871-3))^2 ≤ i/(100*(2*2960+1+1)) := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 100*(2*2960+1+1))).mpr
  refine le_trans (Nat.mul_le_mul_left _
    (by decide : 100*(2*2960+1+1) ≤ (2:ℕ)^20)) ?_
  rw [← pow_mul,← pow_add]
  exact hi

private theorem few {i n h t j : ℕ} {z : Res h}
    (hi : 2^3498 ≤ i) (hn : n = 9*i/10)
    (hz : z * 3^h ≠ 0) (hij : i+j=h) (ht : 2*n+2 ≤ t)
    (S : Finset (Word (2*n))) (hw : ∀ w ∈ S, wt w ≤ i)
    (hs : ∀ w ∈ S, lowCount h z t j pairRho w < 2960)
    (hq : ∀ w ∈ S, totalUnits h z t j w < 793) :
    (S.card:ℝ) ≤ 107 / (8000 * 20^10) * 4^n := by
  have hmin : 100*(871+1) ≤ i :=
    (show 100*(871+1) ≤ (2:ℕ)^20 by decide).trans
      ((Nat.pow_le_pow_right (by decide) (by decide : 20 ≤ 3498)).trans hi)
  have hk : ((2*2960+1+1:ℕ):ℝ) * (earlyCost i (i/592200) + fraction 871 793) ≤
      107 / (8000 * 20^10) := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (early_small hi) forced_small)
      (by positivity)) ?_
    norm_num [eps]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (by positivity : (0:ℝ) ≤ 4^n))
  refine phase_words (M := 2960) (g := 871) (J := 793)
    ((by decide : 1000 ≤ 100*(871+1)).trans hmin) hmin (by decide) (window_length hi) hn S
    (fun w => red z t j (pc w)) (fun w => phaseCarry z t j (pc w))
    (fun _ _ _ he => red_history z t j he)
    (fun w _ => red_chain z hij (pc w) ht)
    (fun w _ => red_centered z hij t (pc w) n) ?_ ?_ ?_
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
  · intro w hmem
    exact (red_marked z hij t w).trans (hq w hmem).le

theorem attenuation :
    ∀ i n h : ℕ, 2^3498 ≤ i → n = 9*i/10 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        (20:ℝ)^10 * (∑ w ∈ S, prodDamp h z t j w) ≤ 4^n / 2 := by
  intro i n h hi hn z hz t j hij ht S hw
  let p := fun w : Word (2*n) => lowCount h z t j pairRho w < 2960
  let q := fun w : Word (2*n) => totalUnits h z t j w < 793
  let F := fun w : Word (2*n) => prodDamp h z t j w
  let U := S.filter p
  have ha : (∑ w ∈ S.filter (fun w => ¬ p w), F w) ≤ 4^n * (1 / (4 * 20^12)) :=
    (sum_prodDamp_many h z t j n 2960 pairRho_nonneg pairRho_lt_one.le _
      (fun _ h' => le_of_not_gt (mem_filter.mp h').2)).trans
        (mul_le_mul_of_nonneg_left Trimmed.Optimized.quota (by positivity))
  have hb : (∑ w ∈ U.filter (fun w => ¬ q w), F w) ≤ 4^n * (243 / (500 * 20^10)) :=
    (many_units_at 793 h z t j n _
      (fun _ h' => le_of_not_gt (mem_filter.mp h').2)).trans
        (mul_le_mul_of_nonneg_left quota_outer (by positivity))
  have hf : (∑ w ∈ U.filter q, F w) ≤ 107 / (8000 * 20^10) * 4^n := by
    calc
      _ ≤ ∑ _w ∈ U.filter q, (1:ℝ) := sum_le_sum (fun w _ => prodDamp_le_one h z t j w)
      _ = ((U.filter q).card:ℝ) := by simp
      _ ≤ _ := few hi hn hz hij ht _
        (fun w hw' => hw w (mem_filter.mp (mem_filter.mp hw').1).1)
        (fun _ hw' => (mem_filter.mp (mem_filter.mp hw').1).2)
        (fun _ hw' => (mem_filter.mp hw').2)
  change (20:ℝ)^10 * (∑ w ∈ S, F w) ≤ _
  rw [← sum_filter_add_sum_filter_not S p F,← sum_filter_add_sum_filter_not (S.filter p) q F]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hf hb) ha)
    (by positivity : (0:ℝ) ≤ 20^10)).trans_eq ?_
  ring

end CollatzDeltaOne.Positive.Trimmed.Optimized.MomentTen
end
