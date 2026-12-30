import CollatzDeltaOne.Positive.TowardOne.Early
import CollatzDeltaOne.Positive.TowardOne.Linear

/-! Ten powers of the primitive variable leave seven at the histogram
stage. After summing the linear losses, five powers pay for the cutoff.
The fixed window needs only 539 pairs and a budget of 483 units. -/
noncomputable section
namespace CollatzDeltaOne.Positive.TowardOne.Early
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open CollatzDeltaOne.Positive.Effective CollatzDeltaOne.Positive.TowardOne.Window
open Filter Topology
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

private theorem outer_payment : ((96205:ℝ)/100000)^483 ≤ 93 / (200 * (6:ℝ)^10) := by
  have h23 : ((96205:ℝ)/100000)^23 ≤ (41072:ℝ)/100000 := by norm_num
  calc
    ((96205:ℝ)/100000)^483 = (((96205:ℝ)/100000)^23)^21 := pow_mul _ 23 21
    _ ≤ ((41072:ℝ)/100000)^21 := pow_le_pow_left₀ (by norm_num) h23 21
    _ ≤ 93 / (200 * (6:ℝ)^10) := by norm_num

private def allowance : ℝ := 3 / (200 * 6^10 * 5922)

private theorem early_small {i : ℕ} (hi : 2^2172 ≤ i) :
    earlyCost i (i/2368800) ≤ allowance := by
  let L := i/2368800
  have ht : geomCut 1 (121/128) (2368800*(3/2)) allowance ≤ 2^130 := by
    unfold geomCut
    apply Nat.ceil_le.mpr
    norm_num [allowance,geom,ConditionalClosure.Reciprocal20.expConstant,Nat.factorial]
  have hl : 2^130 ≤ L := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2368800)).mpr
    exact le_trans (by decide : (2:ℕ)^130 * 2368800 ≤ 2^152)
      ((Nat.pow_le_pow_right (by decide) (by decide : 152 ≤ 2172)).trans hi)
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

set_option exponentiation.threshold 4400 in
private theorem forced_small : fraction 539 483 ≤ allowance := by
  norm_num [fraction,allowance]

theorem window_length {i : ℕ} (hi : 2^2172 ≤ i) :
    (2^(2*539-3))^2 ≤ i/(400*(2*2960+1+1)) := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 400*(2*2960+1+1))).mpr
  refine le_trans (Nat.mul_le_mul_left _
    (by decide : 400*(2*2960+1+1) ≤ (2:ℕ)^22)) ?_
  rw [← pow_mul,← pow_add]
  exact hi

private theorem few {i n h t j : ℕ} {z : Res h}
    (hi : 2^2172 ≤ i) (hn : n = 4*i/5)
    (hz : z * 3^h ≠ 0) (hij : i+j=h) (ht : 2*n+2 ≤ t)
    (S : Finset (Word (2*n))) (hw : ∀ w ∈ S, wt w ≤ i)
    (hs : ∀ w ∈ S, lowCount h z t j pairRho w < 2960)
    (hq : ∀ w ∈ S, totalUnits h z t j w < 483) :
    (S.card:ℝ) ≤ 3 / (100 * 6^10) * 4^n := by
  have hmin : 400*(539+1) ≤ i :=
    (show 400*(539+1) ≤ (2:ℕ)^22 by decide).trans
      ((Nat.pow_le_pow_right (by decide) (by decide : 22 ≤ 2172)).trans hi)
  have hk : ((2*2960+1+1:ℕ):ℝ) * (earlyCost i (i/2368800) + fraction 539 483) ≤
      3 / (100 * 6^10) := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (early_small hi) forced_small)
      (by positivity)) ?_
    norm_num [allowance]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (by positivity : (0:ℝ) ≤ 4^n))
  have hfit : 5922*(i/2368800) + 23*(i+1)/29 + (539+1) ≤ n := by omega
  refine phase_words_at (r := i) (M := 2960) (g := 539) (J := 483)
    hfit (by decide) (window_length hi) S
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

theorem fast_attenuation :
    ∀ i n h : ℕ, 2^2172 ≤ i → n = 4*i/5 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        (6:ℝ)^10 * (∑ w ∈ S, prodDamp h z t j w) ≤ 4^n / 2 := by
  intro i n h hi hn z hz t j hij ht S hw
  let p := fun w : Word (2*n) => lowCount h z t j pairRho w < 2960
  let q := fun w : Word (2*n) => totalUnits h z t j w < 483
  let F := fun w : Word (2*n) => prodDamp h z t j w
  let U := S.filter p
  have ha : (∑ w ∈ S.filter (fun w => ¬ p w), F w) ≤ 4^n * (1 / (200 * 6^10)) :=
    (sum_prodDamp_many h z t j n 2960 pairRho_nonneg pairRho_lt_one.le _
      (fun _ h' => le_of_not_gt (mem_filter.mp h').2)).trans
        (mul_le_mul_of_nonneg_left (Trimmed.Optimized.quota.trans (by norm_num)) (by positivity))
  have hb : (∑ w ∈ U.filter (fun w => ¬ q w), F w) ≤ 4^n * (93 / (200 * 6^10)) :=
    (many_units_at 483 h z t j n _
      (fun _ h' => le_of_not_gt (mem_filter.mp h').2)).trans
        (mul_le_mul_of_nonneg_left outer_payment (by positivity))
  have hf : (∑ w ∈ U.filter q, F w) ≤ 3 / (100 * 6^10) * 4^n := by
    calc
      _ ≤ ∑ _w ∈ U.filter q, (1:ℝ) := sum_le_sum (fun w _ => prodDamp_le_one h z t j w)
      _ = ((U.filter q).card:ℝ) := by simp
      _ ≤ _ := few hi hn hz hij ht _
        (fun w hw' => hw w (mem_filter.mp (mem_filter.mp hw').1).1)
        (fun _ hw' => (mem_filter.mp (mem_filter.mp hw').1).2)
        (fun _ hw' => (mem_filter.mp hw').2)
  change (6:ℝ)^10 * (∑ w ∈ S, F w) ≤ _
  rw [← sum_filter_add_sum_filter_not S p F,← sum_filter_add_sum_filter_not (S.filter p) q F]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hf hb) ha)
    (by positivity : (0:ℝ) ≤ 6^10)).trans_eq ?_
  ring

def priceTen (R : ℕ) : ℝ := ((R:ℝ)+1)^10 + 2 * outsideCost 10

def totalTen (R : ℕ) : ℝ :=
  (128:ℝ)^10 * (4 * geom 10 (3/4) + 3*(3^128+1) * priceTen R)

theorem fast_histogram : 0 ≤ totalTen (2^2172) ∧ ∀ t : ℕ, 1 ≤ t →
    (t:ℝ)^7 * err t ≤ totalTen (2^2172) * (2:ℝ)^t := by
  refine joint_bound_from 7 (priceTen (2^2172)) ?_
  exact coeff_early 10 (2^2172)
    (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) fast_attenuation

private def slope : ℝ := rateScale * (128:ℝ)^10 * (3*(3^128+1))

private def fixedCost : ℝ :=
  rateScale * (128:ℝ)^10 *
    (4 * geom 10 (3/4) + 3*(3^128+1) * (2 * outsideCost 10)) +
  rateScale * geom 7 (99/100)

set_option exponentiation.threshold 650 in
private theorem scalar_bounds :
    fixedCost ≤ (2:ℝ)^550 ∧ slope * (129/128)^10 + 1 ≤ 25 * (2:ℝ)^365 := by
  have f₁₀ : Nat.factorial 10 = 3628800 := by decide
  have f₇ : Nat.factorial 7 = 5040 := by decide
  have e₁₀ : ConditionalClosure.Reciprocal20.expConstant 10 = (2:ℝ)^10 * 3628800 := by
    rw [ConditionalClosure.Reciprocal20.expConstant, f₁₀, Nat.cast_ofNat]
  have e₇ : ConditionalClosure.Reciprocal20.expConstant 7 = (2:ℝ)^7 * 5040 := by
    rw [ConditionalClosure.Reciprocal20.expConstant, f₇, Nat.cast_ofNat]
  norm_num [fixedCost, slope, rateScale, outsideCost, geom, e₁₀, e₇]

private theorem separated (R : ℕ) (hr : 128 ≤ (R:ℝ)) (he : (2:ℝ)^550 ≤ (R:ℝ)^10) :
    rateScale * totalTen R + rateScale * geom 7 (99/100) ≤
      25 * (2:ℝ)^365 * (R:ℝ)^10 := by
  have hu : 0 ≤ slope := by unfold slope rateScale; positivity
  have hx : (R:ℝ)+1 ≤ (129/128)*(R:ℝ) := by linarith only [hr]
  calc
    _ = slope * ((R:ℝ)+1)^10 + fixedCost := by
      unfold slope fixedCost totalTen priceTen
      ring
    _ ≤ slope * ((129/128)*(R:ℝ))^10 + (R:ℝ)^10 :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 10) hu)
        (scalar_bounds.1.trans he)
    _ = (slope * (129/128)^10 + 1) * (R:ℝ)^10 := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right scalar_bounds.2 (by positivity)

private theorem convert_cost (n d : ℕ) (hn : 7 ≤ n) (hl : 550 ≤ n*10)
    (he : 365 + n*10 = d*5) :
    rateScale * totalTen (2^n) + rateScale * geom 7 (99/100) ≤
      25 * (((2^d:ℕ):ℝ))^5 := by
  have h : (1:ℝ) ≤ 2 := by norm_num
  have hr : 128 ≤ (((2^n:ℕ):ℝ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact (show (128:ℝ) ≤ 2^7 by norm_num).trans (pow_le_pow_right₀ h hn)
  have hp : (2:ℝ)^550 ≤ (((2^n:ℕ):ℝ))^10 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    exact pow_le_pow_right₀ h hl
  refine (separated _ hr hp).trans_eq ?_
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul (2:ℝ) n 10,
    ← pow_mul (2:ℝ) d 5, mul_assoc, ← pow_add, he]

theorem fifth_budget : rateScale * totalTen (2^2172) + rateScale * geom 7 (99/100) ≤
    25 * (((2^4417:ℕ):ℝ))^5 :=
  convert_cost 2172 4417 (by decide) (by decide) (by decide)

theorem from_fifth {D q : ℕ}
    (hc' : ∀ {x y : ℕ}, x ≡ y [MOD 3^q] → mass (good (100*D)) x = mass (good (100*D)) y)
    (hD : 500 ≤ D) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : ∀ t : ℕ, 1 ≤ t → (t:ℝ)^7 * err t ≤ A * (2:ℝ)^t)
    (hg : ∀ n : ℕ, ((n:ℝ)+1)^7 * (99/100:ℝ)^n ≤ B)
    (hc : rateScale*A + rateScale*B ≤ 25*(D:ℝ)^5) :
    ∃ δ : ℝ, floorAt q ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  have ht : 50000 ≤ 100*D := Nat.mul_le_mul_left 100 hD
  have hs : 0 ≤ rateScale := by unfold rateScale; positivity
  refine close_at_rank hc' (le_trans (by decide : 2 ≤ (50000:ℕ)) ht)
    (K := TowardOne.tailCostAt 4 D A B) (by unfold TowardOne.tailCostAt; positivity)
    ?_ (TowardOne.linear_rate_at 4 hD he hg)
  have hp : (0:ℝ) < D := Nat.cast_pos.mpr (by omega)
  rw [TowardOne.tailCostAt, Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  exact hc.trans_eq (by ring)

end CollatzDeltaOne.Positive.TowardOne.Early
end
