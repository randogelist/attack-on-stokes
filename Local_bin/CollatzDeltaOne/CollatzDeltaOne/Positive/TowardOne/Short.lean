import CollatzDeltaOne.Positive.TowardOne.Forcing
import CollatzDeltaOne.Positive.Trimmed.Optimized.Threshold
import CollatzDeltaOne.Positive.Trimmed.Optimized.Budget

/-! Two predictable damping thresholds. The original one controls whether
a carry-free block exists. The stronger one pays for the rare symbols in
the short phase code, independently of the size of the modulus. -/
noncomputable section
namespace CollatzDeltaOne.Positive.TowardOne.Window
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open CollatzDeltaOne.Positive.Effective
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def rho : ℝ := Real.cos (1249 * Real.pi / 10000)

theorem rho_nonneg : 0 ≤ rho := by
  unfold rho
  apply Real.cos_nonneg_of_mem_Icc
  constructor <;> linarith only [Real.pi_pos]

theorem rho_lt_one : rho < 1 := by
  have hx : 1249 * Real.pi / 10000 ≤ Real.pi := by linarith only [Real.pi_pos]
  simpa only [rho, Real.cos_zero] using
    Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) hx (by positivity)

private theorem pair_norm_sq (θ : ℝ) :
    ‖(1 : ℂ) + Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)‖^2 =
      (2 * Real.cos θ)^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_one,
    one_mul, Complex.conj_re, Complex.exp_ofReal_mul_I_re,
    Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, Real.cos_two_mul]
  ring

/-- Chord bound on the centered interval for the positive character. -/
theorem centered_norm {D : ℕ} [NeZero D] (b : ℤ)
    (hc : 2 * |b| ≤ (D : ℤ)) (hl : 1249 * (D : ℤ) ≤ 10000 * |b|) :
    ‖(1 : ℂ) + ZMod.stdAddChar (b : ZMod D)‖ ≤ 2 * rho := by
  let θ := Real.pi * (b : ℝ) / (D : ℝ)
  have hD : 0 < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have hc' : 2 * |(b : ℝ)| ≤ (D : ℝ) := by exact_mod_cast hc
  have hl' : 1249 * (D : ℝ) ≤ 10000 * |(b : ℝ)| := by exact_mod_cast hl
  have hθ : |θ| = Real.pi * |(b : ℝ)| / (D : ℝ) := by
    unfold θ
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hD]
  have low : 1249 * Real.pi / 10000 ≤ |θ| := by
    rw [hθ, le_div_iff₀ hD]
    linarith only [mul_le_mul_of_nonneg_left hl' Real.pi_pos.le]
  have high : |θ| ≤ Real.pi/2 := by
    rw [hθ, div_le_iff₀ hD]
    linarith only [mul_le_mul_of_nonneg_left hc' Real.pi_pos.le]
  have hn : 0 ≤ Real.cos |θ| :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith only [low, Real.pi_pos], high⟩
  have hu : Real.cos |θ| ≤ rho :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith only [high,Real.pi_pos]) low
  have harg : 2 * (Real.pi : ℂ) * Complex.I * b / D =
      ((2 * θ : ℝ) : ℂ) * Complex.I := by
    unfold θ
    push_cast
    ring
  rw [ZMod.stdAddChar_coe, harg]
  have hlhs := norm_nonneg ((1 : ℂ) + Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I))
  have hrhs : 0 ≤ 2 * rho := mul_nonneg (by norm_num) rho_nonneg
  apply (sq_le_sq₀ hlhs hrhs).mp
  rw [pair_norm_sq, ← Real.cos_abs θ]
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num) hn)
    (mul_le_mul_of_nonneg_left hu (by norm_num)) 2

theorem phase_bound {h : ℕ} (z : Res h) (t j : ℕ) (c : ℕ → ℕ) (k : ℕ)
    (hl : 1249 * (3 : ℤ)^(h+1) ≤ 10000 * |phaseLift z t j c k|) :
    ‖(1 : ℂ) + ZMod.stdAddChar (pairPhase z t j c k)‖ ≤ 2 * rho := by
  rw [← phaseLift_cast]
  apply centered_norm
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using phaseLift_centered z t j c k
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using hl

theorem red_marked {h i j : ℕ} (z : Res h) (hij : i+j=h)
    (t : ℕ) (c : ℕ → ℕ) (n : ℕ) :
    (marked (3^(i+1)) (red z t j c) n).card ≤
      ((range n).filter (fun k =>
        ‖(1 : ℂ) + ZMod.stdAddChar (pairPhase z t j c k)‖ ≤ 2*rho)).card := by
  apply card_le_card
  intro k hk
  unfold marked at hk
  obtain ⟨hk,hl⟩ := mem_filter.mp hk
  refine mem_filter.mpr ⟨hk, phase_bound z t j c k ?_⟩
  have hp : (0 : ℤ) < 3^j := by positivity
  rw [← red_mul z (show j ≤ h by omega), abs_mul, abs_of_pos hp, show (3:ℤ)^(h+1) = 3^j * 3^(i+1) by
    rw [← pow_add,show j+(i+1)=h+1 by omega],
    mul_left_comm (10000 : ℤ),mul_left_comm (1249 : ℤ)]
  exact mul_le_mul_of_nonneg_left hl hp.le


private theorem quota_outer : ((1+rho)/2)^984 ≤ 1 / (8 * (20:ℝ)^12) := by
  have ht : (1949:ℝ)/10000 ≤ Real.sin (1249*π/20000) := by
    refine le_trans ?_ (Real.sin_ge_sub_cube (show 0 ≤ 1249*π/20000 by positivity))
    have hc : (1249*π/20000)^3 ≤ (1962/10000:ℝ)^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_d4]) _
    linarith only [hc, Real.pi_gt_d6]
  have hs : (1+rho)/2 ≤ (96205:ℝ)/100000 := by
    unfold rho
    rw [show 1249*π/10000 = 2*(1249*π/20000) by ring, Real.cos_two_mul_eq_one_sub]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1949/10000) ht 2]
  have hp : (0:ℝ) ≤ (1+rho)/2 := by linarith only [rho_nonneg]
  have h24 : ((1+rho)/2)^24 ≤ (39514:ℝ)/100000 :=
    (pow_le_pow_left₀ hp hs 24).trans (by norm_num)
  calc
    ((1+rho)/2)^984 = (((1+rho)/2)^24)^41 := pow_mul ((1+rho)/2) 24 41
    _ ≤ ((39514:ℝ)/100000)^41 := pow_le_pow_left₀ (pow_nonneg hp 24) h24 41
    _ ≤ 1 / (8 * (20:ℝ)^12) := by norm_num

private def eps : ℝ := 1 / (16 * 20^12 * 5922)

private theorem early_small {i : ℕ} (hi : 2^8574 ≤ i) :
    earlyCost i (i/592200) ≤ eps := by
  let L := i/592200
  have ht : geomCut 1 (121/128) (592200*(3/2)) eps ≤ 2^130 := by
    unfold geomCut
    apply Nat.ceil_le.mpr
    norm_num [eps,geom,ConditionalClosure.Reciprocal20.expConstant,Nat.factorial]
  have hl : 2^130 ≤ L := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 592200)).mpr
    exact le_trans (by decide : (2:ℕ)^130 * 592200 ≤ 2^150)
      ((Nat.pow_le_pow_right (by decide) (by decide : 150 ≤ 8574)).trans hi)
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
private theorem forced_small : fraction 2140 984 ≤ eps := by
  norm_num [fraction,eps]

theorem window_length {i : ℕ} (hi : 2^8574 ≤ i) :
    (2^(2*2140-3))^2 ≤ i/(100*(2*2960+1+1)) := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 100*(2*2960+1+1))).mpr
  refine le_trans (Nat.mul_le_mul_left _
    (by decide : 100*(2*2960+1+1) ≤ (2:ℕ)^20)) ?_
  rw [← pow_mul,← pow_add]
  exact hi

private theorem few {i n h t j : ℕ} {z : Res h}
    (hi : 2^8574 ≤ i) (hn : n = 9*i/10)
    (hz : z * 3^h ≠ 0) (hij : i+j=h) (ht : 2*n+2 ≤ t)
    (S : Finset (Word (2*n))) (hw : ∀ w ∈ S, wt w ≤ i)
    (hs : ∀ w ∈ S, lowCount h z t j pairRho w < 2960)
    (hq : ∀ w ∈ S, lowCount h z t j rho w < 984) :
    (S.card:ℝ) ≤ 1 / (8 * 20^12) * 4^n := by
  have hmin : 100*(2140+1) ≤ i :=
    (show 100*(2140+1) ≤ (2:ℕ)^20 by decide).trans
      ((Nat.pow_le_pow_right (by decide) (by decide : 20 ≤ 8574)).trans hi)
  have hk : ((2*2960+1+1:ℕ):ℝ) * (earlyCost i (i/592200) + fraction 2140 984) ≤
      1 / (8 * 20^12) := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (early_small hi) forced_small)
      (by positivity)) ?_
    norm_num [eps]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (by positivity : (0:ℝ) ≤ 4^n))
  refine phase_words (M := 2960) (g := 2140) (J := 984)
    ((by decide : 1000 ≤ 100*(2140+1)).trans hmin) hmin (by decide) (window_length hi) hn S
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
    refine (red_marked z hij t (pc w) n).trans (le_trans ?_ (hq w hmem).le)
    unfold lowCount
    apply Finset.card_le_card
    intro k hk
    obtain ⟨hk, hnorm⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨hk, ?_⟩
    simpa only [pairPhase, sum_pc, phaseAt] using hnorm

theorem attenuation :
    ∀ i n h : ℕ, 2^8574 ≤ i → n = 9*i/10 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        (20:ℝ)^12 * (∑ w ∈ S, prodDamp h z t j w) ≤ 4^n / 2 := by
  intro i n h hi hn z hz t j hij ht S hw
  let p := fun w : Word (2*n) => lowCount h z t j pairRho w < 2960
  let q := fun w : Word (2*n) => lowCount h z t j rho w < 984
  let F := fun w : Word (2*n) => prodDamp h z t j w
  let U := S.filter p
  have ha : (∑ w ∈ S.filter (fun w => ¬ p w), F w) ≤ 4^n * (1 / (4 * 20^12)) :=
    (sum_prodDamp_many h z t j n 2960 pairRho_nonneg pairRho_lt_one.le _
      (fun _ h' => le_of_not_gt (mem_filter.mp h').2)).trans
        (mul_le_mul_of_nonneg_left Trimmed.Optimized.quota (by positivity))
  have hb : (∑ w ∈ U.filter (fun w => ¬ q w), F w) ≤ 4^n * (1 / (8 * 20^12)) :=
    (sum_prodDamp_many h z t j n 984 rho_nonneg rho_lt_one.le _
      (fun _ h' => le_of_not_gt (mem_filter.mp h').2)).trans
        (mul_le_mul_of_nonneg_left quota_outer (by positivity))
  have hf : (∑ w ∈ U.filter q, F w) ≤ 1 / (8 * 20^12) * 4^n := by
    calc
      _ ≤ ∑ _w ∈ U.filter q, (1:ℝ) := sum_le_sum (fun w _ => prodDamp_le_one h z t j w)
      _ = ((U.filter q).card:ℝ) := by simp
      _ ≤ _ := few hi hn hz hij ht _
        (fun w hw' => hw w (mem_filter.mp (mem_filter.mp hw').1).1)
        (fun _ hw' => (mem_filter.mp (mem_filter.mp hw').1).2)
        (fun _ hw' => (mem_filter.mp hw').2)
  change (20:ℝ)^12 * (∑ w ∈ S, F w) ≤ _
  rw [← sum_filter_add_sum_filter_not S p F,← sum_filter_add_sum_filter_not (S.filter p) q F]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hf hb) ha)
    (by positivity : (0:ℝ) ≤ 20^12)).trans_eq ?_
  ring

open Trimmed.Optimized

theorem short_histogram :
    0 ≤ total (2^8574) ∧ ∀ t : ℕ, 1 ≤ t →
      (t:ℝ)^9 * err t ≤ total (2^8574) * (2:ℝ)^t := by
  refine Effective.joint_bound_from 9 (price (2^8574)) ?_
  exact Effective.coeff_of_attenuation 12 (2^8574)
    (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) attenuation

end CollatzDeltaOne.Positive.TowardOne.Window
end
