import CollatzDeltaOne.Positive.Windows.Staged
import CollatzDeltaOne.Positive.Windows.Spaced

/-!
The refined window uses the two separate binomial tails and matches
the number of initial residue classes to the parity of the coefficient.
At the first stage the early-exit requirement is much weaker. Use its
own cutoff, then the common larger one from the staged estimate.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Refined
open CollatzDeltaOne.Positive.Trimmed.Optimized
open CollatzDeltaOne.Positive.TowardOne.Fan
open CollatzDeltaOne.Positive.TowardOne
open CollatzDeltaOne.Positive.TowardOne.Window
open CollatzUniformPrefixBound.Carry
open CollatzDeltaOne.Positive.Effective
open Finset Filter Topology CollatzUniformPrefixBound
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

private def allowance : ℝ := 1 / (1000 * 5^1)

private theorem early_small {i : ℕ} (hi : 2^73 ≤ i) :
    earlyCost i (i/16581600) ≤ allowance := by
  let L := i/16581600
  have ht : geomCut 1 (121/128) (16581600*(3/2)) allowance ≤ 2^49 := by
    unfold geomCut
    apply Nat.ceil_le.mpr
    norm_num [allowance,geom,ConditionalClosure.Reciprocal20.expConstant,Nat.factorial]
  have hl : 2^49 ≤ L := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 16581600)).mpr
    exact le_trans (by decide : (2:ℕ)^49 * 16581600 ≤ 2^73)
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
  refine Staged.attenuation_from (A := 5 / (4 * ((2^(2*g-3):ℕ):ℝ))) (B := 2)
    hk hg htop hm.1 (by positivity) (by norm_num) ?_ ?_ avg
  · intro i hi
    exact sharp_estimate hg (window_length hlen hi)
  · intro i hi
    rcases hm.2 with he | hlarge
    · subst k
      exact early_small ((Nat.pow_le_pow_right (by decide) hm.1).trans hi)
    · have hmin : 2^94 ≤ i := (Nat.pow_le_pow_right (by decide) hlarge).trans hi
      have hpow : (5:ℝ)^k ≤ 5^10 := pow_le_pow_right₀ (by norm_num) hk
      exact (Staged.early_small hmin).trans (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hpow (by norm_num)))

theorem stage1 : Staged.Bound 1 40 := by
  refine Cross.coeff_five_from 1 (2^78) ((2:ℝ)^40) (one_le_pow₀ (by decide)) ?_ ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · intro h z _ t i j _ hi
    simpa only [pow_one] using Staged.atom_below 39 h z t i j hi
  · exact attenuation (k := 1) (g := 13) (m := 78) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num [sharpCost, averageCost])

theorem stage2 : Staged.Bound 2 154 := by
  refine Staged.raise_order 1 40 114 stage1 ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · exact attenuation (k := 2) (g := 22) (m := 114) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num [sharpCost, averageCost])

theorem stage3 : Staged.Bound 3 300 := by
  refine Staged.raise_order 2 154 146 stage2 ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · exact attenuation (k := 3) (g := 30) (m := 146) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num [sharpCost, averageCost])

theorem stage4 : Staged.Bound 4 482 := by
  refine Staged.raise_order 3 300 182 stage3 ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · exact attenuation (k := 4) (g := 39) (m := 182) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num [sharpCost, averageCost])

theorem stage5 : Staged.Bound 5 696 := by
  refine Staged.raise_order 4 482 214 stage4 ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · exact attenuation (k := 5) (g := 47) (m := 214) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num [sharpCost, averageCost])

theorem stage6 : Staged.Bound 6 946 := by
  refine Staged.raise_order 5 696 250 stage5 ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · exact attenuation (k := 6) (g := 56) (m := 250) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num [sharpCost, averageCost])

theorem stage7 : Staged.Bound 7 1228 := by
  refine Staged.raise_order 6 946 282 stage6 ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · exact attenuation (k := 7) (g := 64) (m := 282) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num [sharpCost, averageCost])

theorem stage8 : Staged.Bound 8 1546 := by
  refine Staged.raise_order 7 1228 318 stage7 ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · exact attenuation (k := 8) (g := 73) (m := 318) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num [sharpCost, averageCost])

theorem stage9 : Staged.Bound 9 1900 := by
  refine Staged.raise_order 8 1546 354 stage8 ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · exact attenuation (k := 9) (g := 82) (m := 354) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num [sharpCost, averageCost])

theorem stage10 : Staged.Bound 10 2286 := by
  refine Staged.raise_order 9 1900 386 stage9 ?_ ?_
  · norm_num [Cross.outsideFive, geom, ConditionalClosure.Reciprocal20.expConstant,
      Nat.factorial]
  · exact attenuation (k := 10) (g := 90) (m := 386) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num [sharpCost, averageCost])

def cutoff : ℕ :=
  369213486801262911761629765840566929584568981671580936215757974025968768323154502869097762409553419881531830225321415744217

def start : ℕ := 100 * cutoff
def bound : ℝ := floorAt (TowardOne.Median.rank start)
def total : ℝ := (128:ℝ)^10 * (4 * geom 10 (3/4) + 3*2 * (2:ℝ)^2286)

theorem histogram : 0 ≤ total ∧ ∀ t : ℕ, 3^128 ≤ t →
    (t:ℝ)^8 * err t ≤ total * (2:ℝ)^t := by
  refine Energy.joint_bound_from 8 ((2:ℝ)^2286) ?_
  exact ⟨by positivity, stage10⟩

def price : ℝ := Rate.constant * total + Rate.constant * geom 8 (99/100)

/-- Both sides of the integer cutoff for the sixth-power estimate. -/
theorem tight :
    price ≤ 25 * (cutoff:ℝ)^6 ∧ 25 * ((cutoff:ℝ)-1)^6 < price := by
  norm_num [cutoff, price, total, Rate.constant, geom,
    ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

theorem density : 0 < bound ∧
    ∃ δ : ℝ, bound ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨ha, he⟩ := histogram
  obtain ⟨hb, hg⟩ := geom_bound 8 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  exact ⟨floorAt_pos _, Staged.from_sixth (D := cutoff) (by decide) (by decide)
    ha hb he hg tight.1⟩

theorem digits_le : TowardOne.Median.rank start ≤ 2*10^124 := by decide

theorem decimal :
    ∃ δ : ℝ, Checked.decimalFloor 124 < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) :=
  Checked.decimal_of_digits 124 (TowardOne.Median.rank start) digits_le density.2

#print axioms stage10
#print axioms histogram
#print axioms tight
#print axioms decimal

end CollatzDeltaOne.Positive.Windows.Refined
end
