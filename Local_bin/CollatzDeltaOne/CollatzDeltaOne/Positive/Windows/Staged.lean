import CollatzDeltaOne.Positive.Windows.Shorter
import CollatzDeltaOne.Positive.Windows.Spaced

/-!
The initial moment uses a single binomial atom. Each subsequent
moment costs just one factor of the new cutoff. The weight distribution
on each side and the parity of the coefficient determine the window cost.
-/

noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Staged
open CollatzDeltaOne.Positive.Trimmed.Optimized.Cross
open CollatzDeltaOne.Positive.Trimmed.Optimized
open Filter Topology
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

private theorem atom_char_norm {h : ℕ} (u : Res h) :
    ‖ZMod.stdAddChar u‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

private theorem transform_le_choose (h : ℕ) (z : Res h) (t i j : ℕ) :
    ‖cyclicFT (sMass t h i j) z‖ ≤ (Nat.choose t i : ℝ) := by
  rw [sMass_ft_sum]
  refine (norm_sum_le _ _).trans ?_
  simp only [atom_char_norm, sum_const, nsmul_eq_mul, mul_one, slice_card, le_refl]

private theorem choose_atom (t i : ℕ) :
    (Nat.choose t i : ℝ) * Real.sqrt (((t/2:ℕ):ℝ)+1) ≤ (2:ℝ)^t := by
  let l := t/2
  have he (j : ℕ) :
      (Nat.choose (2*l) j : ℝ) * Real.sqrt ((l:ℝ)+1) ≤ (2:ℝ)^(2*l) := by
    have hh := slice_atom l j
    rw [slice_card, le_div_iff₀ (by positivity)] at hh
    rw [pow_mul, show (2:ℝ)^2 = 4 by norm_num]
    exact hh
  change (Nat.choose t i : ℝ) * Real.sqrt ((l:ℝ)+1) ≤ (2:ℝ)^t
  rcases (show t = 2*l ∨ t = 2*l+1 by unfold l; omega) with ht | ht
  · rw [ht]
    exact he i
  · rw [ht, pow_succ]
    cases i with
    | zero =>
      have hh := he 0
      rw [Nat.choose_zero_right] at hh ⊢
      exact hh.trans (le_mul_of_one_le_right (by positivity) (by norm_num))
    | succ i =>
      rw [Nat.choose_succ_succ' (2*l) i, Nat.cast_add, add_mul, mul_two]
      exact add_le_add (he i) (he (i+1))

/-- Initial order-one bound below the first attenuation threshold. -/
theorem atom_below (e : ℕ) (h : ℕ) (z : Res h) (t i j : ℕ) (hi : i < 2^(2*e)) :
    ((i:ℝ)+1) * coeff h z t i j ≤ (2:ℝ)^(e+1) := by
  rw [coeff, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (transform_le_choose h z t i j)
    (by positivity : 0 ≤ (i:ℝ)+1)).trans ?_
  by_cases hit : i ≤ t
  · have hs : (i:ℝ)+1 ≤ (2:ℝ)^(2*e) := by
      exact_mod_cast (show i+1 ≤ 2^(2*e) from hi)
    have hw : (i:ℝ)+1 ≤ 2 * (((t/2:ℕ):ℝ)+1) := by
      exact_mod_cast (show i+1 ≤ 2 * (t/2+1) by omega)
    have hscale : (i:ℝ)+1 ≤ (2:ℝ)^(e+1) * Real.sqrt (((t/2:ℕ):ℝ)+1) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc
        _ = ((i:ℝ)+1) * ((i:ℝ)+1) := sq _
        _ ≤ (2:ℝ)^(2*e) * (2 * (((t/2:ℕ):ℝ)+1)) :=
          mul_le_mul hs hw (by positivity) (by positivity)
        _ ≤ _ := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← pow_mul, mul_comm 2 e, show (e+1)*2 = e*2+2 by omega, pow_add]
          exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    calc
      _ ≤ (2:ℝ)^(e+1) * Real.sqrt (((t/2:ℕ):ℝ)+1) * (Nat.choose t i : ℝ) :=
        mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = (2:ℝ)^(e+1) * ((Nat.choose t i : ℝ) * Real.sqrt (((t/2:ℕ):ℝ)+1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (choose_atom t i) (by positivity)
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hit), Nat.cast_zero, mul_zero]
    positivity

theorem atom_initial (h : ℕ) (z : Res h) (t i j : ℕ) (hi : i < 2^110) :
    ((i:ℝ)+1) * coeff h z t i j ≤ (2:ℝ)^56 := by
  exact atom_below 55 h z t i j hi

def Bound (k P : ℕ) : Prop :=
  ∀ h : ℕ, ∀ z : Res h, z*3^h ≠ 0 → ∀ t i j : ℕ, i+j=h →
    ((i:ℝ)+1)^k * coeff h z t i j ≤ (2:ℝ)^P

theorem raise_order (k p m : ℕ) (prev : Bound k p)
    (price : 100 * outsideFive (k+1) ≤ (2:ℝ)^(m+p))
    (hd :
    ∀ i n h : ℕ, 2^m ≤ i → n = 199*i/250 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        (5:ℝ)^(k+1) * (∑ w ∈ S, prodDamp h z t j w) ≤ (99/100)*4^n) :
    Bound (k+1) (m+p) := by
  refine Cross.coeff_five_from (k+1) (2^m) ((2:ℝ)^(m+p)) (one_le_pow₀ (by decide)) price ?_ hd
  intro h z hz t i j hij hi
  have hsmall : (i:ℝ)+1 ≤ (2:ℝ)^m := by
    exact_mod_cast (show i+1 ≤ 2^m from hi)
  rw [pow_succ', mul_assoc, pow_add]
  exact mul_le_mul hsmall (prev h z hz t i j hij)
    (mul_nonneg (by positivity) (coeff_nonneg h z t i j)) (by positivity)

def allowance : ℝ := 1 / (1000 * 5^10)

theorem early_small {i : ℕ} (hi : 2^94 ≤ i) :
    earlyCost i (i/16581600) ≤ allowance := by
  let L := i/16581600
  have ht : geomCut 1 (121/128) (16581600*(3/2)) allowance ≤ 2^70 := by
    unfold geomCut
    apply Nat.ceil_le.mpr
    norm_num [allowance,geom,ConditionalClosure.Reciprocal20.expConstant,Nat.factorial]
  have hl : 2^70 ≤ L := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 16581600)).mpr
    exact le_trans (by decide : (2:ℕ)^70 * 16581600 ≤ 2^94)
      hi
  have he := geom_small 1 (by norm_num : (0:ℝ) < 121/128) (by norm_num)
    (by norm_num : (0:ℝ) ≤ 16581600*(3/2)) (by unfold allowance; positivity : 0 < allowance)
    L (ht.trans hl)
  have hu : (i:ℝ)+1 ≤ 16581600*((L:ℝ)+1) := by
    have hh : i < (L+1)*16581600 := (Nat.div_lt_iff_lt_mul
      (by decide : 0 < 16581600)).mp (Nat.lt_succ_self L)
    rw [mul_comm]
    exact_mod_cast (show i+1 ≤ (L+1)*16581600 from hh)
  rw [pow_one,mul_right_comm (16581600:ℝ) (3/2)] at he
  refine le_trans ?_ he
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by norm_num)) (by positivity)

private theorem few {k g m : ℕ} {A B : ℝ} (hk : k ≤ 10) (hg : 2 ≤ g) (htop : g ≤ 109)
    (hm : 73 ≤ m) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (win : ∀ i : ℕ, 2^m ≤ i → MiddleEstimate g (i/16581600) A B)
    (early : ∀ i : ℕ, 2^m ≤ i → earlyCost i (i/16581600) ≤ 1 / (1000 * 5^k))
    (avg : averageCost g A B ≤ 6915 / (8000 * 5^k))
    {i n h t j : ℕ} {z : Res h}
    (hi : 2^m ≤ i) (hn : n = 199*i/250)
    (hz : z * 3^h ≠ 0) (hij : i+j=h) (ht : 2*n+2 ≤ t)
    (S : Finset (Word (2*n))) (hw : ∀ w ∈ S, wt w ≤ i)
    (hs : ∀ w ∈ S, lowCount h z t j pairRho w < 2960) :
    (∑ w ∈ S, prodDamp h z t j w) ≤ 989 / (1000 * 5^k) * 4^n := by
  have hmin : 2^73 ≤ i := (Nat.pow_le_pow_right (by decide) hm).trans hi
  have he := early i hi
  have hsum : (8/7) * (earlyCost i (i/16581600) + averageCost g A B) ≤ 989 / (1000 * 5^k) := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add he avg)
      (by positivity)) ?_
    have hp : (0:ℝ) < 5^k := by positivity
    field_simp <;> norm_num <;> ring_nf
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (by positivity : (0:ℝ) ≤ 4^n))
  rw [mul_assoc]
  have hfit : 47376*(i/16581600) + 23*(i+1)/29 + (g+1) ≤ n := by omega
  have hL : 1 ≤ i/16581600 := by omega
  refine Origins.branches (r := i) (M := 2960) (g := g) hfit hL S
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

theorem attenuation_from {k g m : ℕ} {A B : ℝ} (hk : k ≤ 10) (hg : 2 ≤ g) (htop : g ≤ 109)
    (hm : 73 ≤ m) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (win : ∀ i : ℕ, 2^m ≤ i → MiddleEstimate g (i/16581600) A B)
    (early : ∀ i : ℕ, 2^m ≤ i → earlyCost i (i/16581600) ≤ 1 / (1000 * 5^k))
    (avg : averageCost g A B ≤ 6915 / (8000 * 5^k)) :
    ∀ i n h : ℕ, 2^m ≤ i → n = 199*i/250 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        (5:ℝ)^k * (∑ w ∈ S, prodDamp h z t j w) ≤ (99/100)*4^n := by
  intro i n h hi hn z hz t j hij ht S hw
  let p := fun w : Word (2*n) => lowCount h z t j pairRho w < 2960
  let F := fun w : Word (2*n) => prodDamp h z t j w
  let U := S.filter p
  have hq : (1:ℝ) / (1000 * 5^10) ≤ 1 / (1000 * 5^k) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) (by norm_num))
  have ha : (∑ w ∈ S.filter (fun w => ¬ p w), F w) ≤ 4^n * (1 / (1000 * 5^k)) :=
    (sum_prodDamp_many h z t j n 2960 pairRho_nonneg pairRho_lt_one.le _
      (fun _ h' => le_of_not_gt (mem_filter.mp h').2)).trans
        (mul_le_mul_of_nonneg_left (Trimmed.Optimized.quota.trans (le_trans (by norm_num) hq)) (by positivity))
  have hf : (∑ w ∈ U, F w) ≤ 989 / (1000 * 5^k) * 4^n :=
    few hk hg htop hm hA hB win early avg hi hn hz hij ht U (fun w h' => hw w (mem_filter.mp h').1)
      (fun _ h' => (mem_filter.mp h').2)
  change (5:ℝ)^k * (∑ w ∈ S, F w) ≤ _
  rw [← sum_filter_add_sum_filter_not S p F]
  refine (mul_le_mul_of_nonneg_left (add_le_add hf ha)
    (by positivity : (0:ℝ) ≤ 5^k)).trans_eq ?_
  have hp : (0:ℝ) < 5^k := by positivity
  field_simp <;> ring

set_option exponentiation.threshold 4000
set_option maxHeartbeats 9600000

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

private theorem window_length {i g m : ℕ} (hlen : (4+(2*g-3))*2+24 ≤ m) (hi : 2^m ≤ i) :
    (16*2^(2*g-3))^2 ≤ i/(2800*(2*2960+1+1)) := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2800*(2*2960+1+1))).mpr
  refine le_trans (Nat.mul_le_mul_left _
    (by decide : 2800*(2*2960+1+1) ≤ (2:ℕ)^24)) ?_
  rw [show (16:ℕ) = 2^4 by decide, ← pow_add, ← pow_mul, ← pow_add]
  exact (Nat.pow_le_pow_right (by decide) hlen).trans hi

theorem attenuation {k g m : ℕ} (hk : k ≤ 10) (hg : 2 ≤ g) (htop : g ≤ 109)
    (hm : 73 ≤ m ∧ (k = 1 ∨ 94 ≤ m)) (hlen : (4+(2*g-3))*2+24 ≤ m)
    (avg : sharpCost g ≤ 6915 / (8000 * 5^k)) :
    ∀ i n h : ℕ, 2^m ≤ i → n = 199*i/250 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        (5:ℝ)^k * (∑ w ∈ S, prodDamp h z t j w) ≤ (99/100)*4^n := by
  refine attenuation_from (A := 5 / (4 * ((2^(2*g-3):ℕ):ℝ))) (B := 2)
    hk hg htop hm.1 (by positivity) (by norm_num) ?_ ?_ avg
  · intro i hi
    exact sharp_estimate hg (window_length hlen hi)
  · intro i hi
    rcases hm.2 with he | hlarge
    · subst k
      exact first_early ((Nat.pow_le_pow_right (by decide) hm.1).trans hi)
    · have hmin : 2^94 ≤ i := (Nat.pow_le_pow_right (by decide) hlarge).trans hi
      have hpow : (5:ℝ)^k ≤ 5^10 := pow_le_pow_right₀ (by norm_num) hk
      exact (early_small hmin).trans (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hpow (by norm_num)))

theorem stage1 : Bound 1 40 := by
  refine Cross.coeff_five_from 1 (2^78) ((2:ℝ)^40) (one_le_pow₀ (by decide)) ?_ ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · intro h z _ t i j _ hi
    simpa only [pow_one] using atom_below 39 h z t i j hi
  · exact attenuation (k := 1) (g := 13) (m := 78) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num [sharpCost, averageCost])

theorem stage2 : Bound 2 154 := by
  refine raise_order 1 40 114 stage1 ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · exact attenuation (k := 2) (g := 22) (m := 114) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num [sharpCost, averageCost])

theorem stage3 : Bound 3 300 := by
  refine raise_order 2 154 146 stage2 ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · exact attenuation (k := 3) (g := 30) (m := 146) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num [sharpCost, averageCost])

theorem stage4 : Bound 4 482 := by
  refine raise_order 3 300 182 stage3 ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · exact attenuation (k := 4) (g := 39) (m := 182) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num [sharpCost, averageCost])

theorem stage5 : Bound 5 696 := by
  refine raise_order 4 482 214 stage4 ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · exact attenuation (k := 5) (g := 47) (m := 214) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num [sharpCost, averageCost])

theorem stage6 : Bound 6 946 := by
  refine raise_order 5 696 250 stage5 ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · exact attenuation (k := 6) (g := 56) (m := 250) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num [sharpCost, averageCost])

theorem stage7 : Bound 7 1228 := by
  refine raise_order 6 946 282 stage6 ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · exact attenuation (k := 7) (g := 64) (m := 282) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num [sharpCost, averageCost])

theorem stage8 : Bound 8 1546 := by
  refine raise_order 7 1228 318 stage7 ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · exact attenuation (k := 8) (g := 73) (m := 318) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num [sharpCost, averageCost])

theorem stage9 : Bound 9 1900 := by
  refine raise_order 8 1546 354 stage8 ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · exact attenuation (k := 9) (g := 82) (m := 354) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num [sharpCost, averageCost])

theorem stage10 : Bound 10 2286 := by
  refine raise_order 9 1900 386 stage9 ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · exact attenuation (k := 10) (g := 90) (m := 386) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num [sharpCost, averageCost])

def start : ℕ := 100 * 2^408
def bound : ℝ := floorAt (TowardOne.Median.rank start)
def total : ℝ := (128:ℝ)^10 * (4 * geom 10 (3/4) + 3*2 * (2:ℝ)^2286)

theorem histogram : 0 ≤ total ∧ ∀ t : ℕ, 3^128 ≤ t →
    (t:ℝ)^8 * err t ≤ total * (2:ℝ)^t := by
  refine Energy.joint_bound_from 8 ((2:ℝ)^2286) ?_
  exact ⟨by positivity, stage10⟩

theorem sixth_budget : Rate.constant * total + Rate.constant * geom 8 (99/100) ≤
    25 * (((2^408:ℕ):ℝ))^6 := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  norm_num [total, Rate.constant, geom, ConditionalClosure.Reciprocal20.expConstant,
    Nat.factorial]

theorem from_sixth {D : ℕ} (hD : 500 ≤ D) (hl : 3^128 ≤ D)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : ∀ t : ℕ, 3^128 ≤ t → (t:ℝ)^8 * err t ≤ A * (2:ℝ)^t)
    (hg : ∀ n : ℕ, ((n:ℝ)+1)^8 * (99/100:ℝ)^n ≤ B)
    (hc : Rate.constant*A + Rate.constant*B ≤ 25*(D:ℝ)^6) :
    ∃ δ : ℝ, floorAt (TowardOne.Median.rank (100*D)) ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  have ht : 50000 ≤ 100*D := Nat.mul_le_mul_left 100 hD
  have hs : 0 ≤ Rate.constant := by unfold Rate.constant; positivity
  refine TowardOne.Median.close_at_rank (le_trans (by decide : 2 ≤ (50000:ℕ)) ht)
    (K := Rate.tailCostAt 5 D A B) (by unfold Rate.tailCostAt; positivity)
    ?_ (Rate.linear_rate_at 5 hD hl he hg)
  have hp : (0:ℝ) < D := Nat.cast_pos.mpr (by omega)
  rw [Rate.tailCostAt, Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  exact hc.trans_eq (by ring)

theorem density : 0 < bound ∧
    ∃ δ : ℝ, bound ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨ha, he⟩ := histogram
  obtain ⟨hb, hg⟩ := geom_bound 8 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  have hd : 500 ≤ (2:ℕ)^408 := Checked.lower_power (b := 9) (by decide) (by decide)
  have hl : 3^128 ≤ (2:ℕ)^408 := Checked.lower_power (b := 256) (by decide) (by decide)
  exact ⟨floorAt_pos _, from_sixth hd hl ha hb he hg sixth_budget⟩

private theorem blocks (a b k i j m n : ℕ)
    (hu : (2:ℕ)^a ≤ 10^b) (hv : 25*(2:ℕ)^i ≤ 10^j)
    (hm : a*k+i = m) (hn : b*k+j = n) :
    25*(2:ℕ)^m ≤ 10^n := by
  subst m
  subst n
  rw [pow_add (2:ℕ) (a*k) i, pow_add (10:ℕ) (b*k) j,
    pow_mul (2:ℕ) a k, pow_mul (10:ℕ) b k, mul_left_comm 25]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hu k) hv

private theorem half_rank {a b : ℕ} (h : 25*a ≤ b) :
    TowardOne.Median.rank (100*a) ≤ 2*b := by
  unfold TowardOne.Median.rank
  omega

private theorem binary_to_decimal : 25*(2:ℕ)^408 ≤ 10^125 :=
  blocks 93 28 4 36 13 408 125
    (by decide) (by decide) (by decide) (by decide)

theorem digits_le : TowardOne.Median.rank start ≤ 2*10^125 :=
  half_rank binary_to_decimal

theorem decimal :
    ∃ δ : ℝ, Checked.decimalFloor 125 < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) :=
  Checked.decimal_of_digits 125 (TowardOne.Median.rank start) digits_le density.2

#print axioms stage10
#print axioms histogram
#print axioms sixth_budget
#print axioms decimal

end CollatzDeltaOne.Positive.Windows.Staged
end
