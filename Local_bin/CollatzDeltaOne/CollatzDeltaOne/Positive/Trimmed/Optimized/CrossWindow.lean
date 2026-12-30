import CollatzDeltaOne.Positive.Trimmed.Optimized.CrossEarly

/-!
Each word has many possible origins for the phase window, so count
word-origin pairs and average before charging the exceptional set.
The damped sum has three parts with relative costs 1, 857 and 132
in units of 1/1000. Their sum leaves 1/100 for irregular weights.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Trimmed.Optimized.Cross
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open CollatzDeltaOne.Positive.Effective CollatzDeltaOne.Positive.TowardOne.Window
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

private theorem outer_payment : ((96205:ℝ)/100000)^420 ≤ 857 / (1000 * (5:ℝ)^10) := by
  have h20 : ((96205:ℝ)/100000)^20 ≤ (46127:ℝ)/100000 := by norm_num
  calc
    ((96205:ℝ)/100000)^420 = (((96205:ℝ)/100000)^20)^21 := pow_mul _ 20 21
    _ ≤ ((46127:ℝ)/100000)^21 := pow_le_pow_left₀ (by norm_num) h20 21
    _ ≤ 857 / (1000 * (5:ℝ)^10) := by norm_num

private def allowance : ℝ := 3 / (1000 * 5^10)

private theorem early_small {i : ℕ} (hi : 2^1401 ≤ i) :
    earlyCost i (i/4737600) ≤ allowance := by
  let L := i/4737600
  have ht : geomCut 1 (121/128) (4737600*(3/2)) allowance ≤ 2^130 := by
    unfold geomCut
    apply Nat.ceil_le.mpr
    norm_num [allowance,geom,ConditionalClosure.Reciprocal20.expConstant,Nat.factorial]
  have hl : 2^130 ≤ L := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4737600)).mpr
    exact le_trans (by decide : (2:ℕ)^130 * 4737600 ≤ 2^153)
      ((Nat.pow_le_pow_right (by decide) (by decide : 153 ≤ 1401)).trans hi)
  have he := geom_small 1 (by norm_num : (0:ℝ) < 121/128) (by norm_num)
    (by norm_num : (0:ℝ) ≤ 4737600*(3/2)) (by unfold allowance; positivity : 0 < allowance)
    L (ht.trans hl)
  have hu : (i:ℝ)+1 ≤ 4737600*((L:ℝ)+1) := by
    have hh : i < (L+1)*4737600 := (Nat.div_lt_iff_lt_mul
      (by decide : 0 < 4737600)).mp (Nat.lt_succ_self L)
    rw [mul_comm]
    exact_mod_cast (show i+1 ≤ (L+1)*4737600 from hh)
  rw [pow_one,mul_right_comm (4737600:ℝ) (3/2)] at he
  refine le_trans ?_ he
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by norm_num)) (by positivity)

set_option exponentiation.threshold 4400 in
private theorem forced_small : fraction 346 419 ≤ 63 / (1000 * 5^10) := by
  norm_num [fraction]

theorem window_length {i : ℕ} (hi : 2^1401 ≤ i) :
    (2^(2*346-3))^2 ≤ i/(800*(2*2960+1+1)) := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 800*(2*2960+1+1))).mpr
  refine le_trans (Nat.mul_le_mul_left _
    (by decide : 800*(2*2960+1+1) ≤ (2:ℕ)^23)) ?_
  rw [← pow_mul,← pow_add]
  exact hi

private theorem few {i n h t j : ℕ} {z : Res h}
    (hi : 2^1401 ≤ i) (hn : n = 199*i/250)
    (hz : z * 3^h ≠ 0) (hij : i+j=h) (ht : 2*n+2 ≤ t)
    (S : Finset (Word (2*n))) (hw : ∀ w ∈ S, wt w ≤ i)
    (hs : ∀ w ∈ S, lowCount h z t j pairRho w < 2960)
    (hq : ∀ w ∈ S, totalUnits h z t j w < 420) :
    (S.card:ℝ) ≤ 132 / (1000 * 5^10) * 4^n := by
  have hmin : 2^23 ≤ i :=
    (Nat.pow_le_pow_right (by decide) (by decide : 23 ≤ 1401)).trans hi
  have hk : (2:ℝ) * (earlyCost i (i/4737600) + fraction 346 419) ≤
      132 / (1000 * 5^10) := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (early_small hi) forced_small)
      (by positivity)) ?_
    norm_num [allowance]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (by positivity : (0:ℝ) ≤ 4^n))
  have hfit : 2*5922*(i/4737600) + 23*(i+1)/29 + (346+1) ≤ n := by omega
  refine phase_words_average (r := i) (M := 2960) (g := 346) (J := 419) (L := i/4737600)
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
    exact (red_marked z hij t w).trans (Nat.le_of_lt_succ (hq w hmem))

theorem fast_attenuation :
    ∀ i n h : ℕ, 2^1401 ≤ i → n = 199*i/250 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        (5:ℝ)^10 * (∑ w ∈ S, prodDamp h z t j w) ≤ (99/100)*4^n := by
  intro i n h hi hn z hz t j hij ht S hw
  let p := fun w : Word (2*n) => lowCount h z t j pairRho w < 2960
  let q := fun w : Word (2*n) => totalUnits h z t j w < 420
  let F := fun w : Word (2*n) => prodDamp h z t j w
  let U := S.filter p
  have ha : (∑ w ∈ S.filter (fun w => ¬ p w), F w) ≤ 4^n * (1 / (1000 * 5^10)) :=
    (sum_prodDamp_many h z t j n 2960 pairRho_nonneg pairRho_lt_one.le _
      (fun _ h' => le_of_not_gt (mem_filter.mp h').2)).trans
        (mul_le_mul_of_nonneg_left (Trimmed.Optimized.quota.trans (by norm_num)) (by positivity))
  have hb : (∑ w ∈ U.filter (fun w => ¬ q w), F w) ≤ 4^n * (857 / (1000 * 5^10)) :=
    (many_units_at 420 h z t j n _
      (fun _ h' => le_of_not_gt (mem_filter.mp h').2)).trans
        (mul_le_mul_of_nonneg_left outer_payment (by positivity))
  have hf : (∑ w ∈ U.filter q, F w) ≤ 132 / (1000 * 5^10) * 4^n := by
    calc
      _ ≤ ∑ _w ∈ U.filter q, (1:ℝ) := sum_le_sum (fun w _ => prodDamp_le_one h z t j w)
      _ = ((U.filter q).card:ℝ) := by simp
      _ ≤ _ := few hi hn hz hij ht _
        (fun w hw' => hw w (mem_filter.mp (mem_filter.mp hw').1).1)
        (fun _ hw' => (mem_filter.mp (mem_filter.mp hw').1).2)
        (fun _ hw' => (mem_filter.mp hw').2)
  change (5:ℝ)^10 * (∑ w ∈ S, F w) ≤ _
  rw [← sum_filter_add_sum_filter_not S p F,← sum_filter_add_sum_filter_not (S.filter p) q F]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hf hb) ha)
    (by positivity : (0:ℝ) ≤ 5^10)).trans_eq ?_
  ring

end CollatzDeltaOne.Positive.Trimmed.Optimized.Cross
end
