import CollatzDeltaOne.Positive.TowardOne.Forcing
import CollatzDeltaOne.Positive.Trimmed.Optimized.Threshold
import CollatzDeltaOne.Positive.Trimmed.Optimized.Budget

/-! Predictable damping for a fixed phase window. The original threshold gives
a carry-free block. Charge one unit for each middle symbol and nine for
each outer symbol using the stronger contraction from 37/100 onwards. -/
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
private theorem centered_norm {D : ℕ} [NeZero D] (b : ℤ)
    (hc : 2 * |b| ≤ (D : ℤ)) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ Real.pi/2)
    (hl : x * (D:ℝ) ≤ Real.pi * |(b:ℝ)|) :
    ‖(1 : ℂ) + ZMod.stdAddChar (b : ZMod D)‖ ≤ 2 * Real.cos x := by
  let θ := Real.pi * (b : ℝ) / (D : ℝ)
  have hD : 0 < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have hc' : 2 * |(b : ℝ)| ≤ (D : ℝ) := by exact_mod_cast hc
  have hθ : |θ| = Real.pi * |(b : ℝ)| / (D : ℝ) := by
    unfold θ
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hD]
  have low : x ≤ |θ| := by rw [hθ,le_div_iff₀ hD]; exact hl
  have high : |θ| ≤ Real.pi/2 := by
    rw [hθ, div_le_iff₀ hD]
    linarith only [mul_le_mul_of_nonneg_left hc' Real.pi_pos.le]
  have hn : 0 ≤ Real.cos |θ| :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith only [low, hx, Real.pi_pos], high⟩
  have hu : Real.cos |θ| ≤ Real.cos x :=
    Real.cos_le_cos_of_nonneg_of_le_pi hx
      (by linarith only [high,Real.pi_pos]) low
  have harg : 2 * (Real.pi : ℂ) * Complex.I * b / D =
      ((2 * θ : ℝ) : ℂ) * Complex.I := by
    unfold θ
    push_cast
    ring
  rw [ZMod.stdAddChar_coe, harg]
  have hlhs := norm_nonneg ((1 : ℂ) + Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I))
  have hrhs : 0 ≤ 2 * Real.cos x := mul_nonneg (by norm_num)
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hx,Real.pi_pos],hx'⟩)
  apply (sq_le_sq₀ hlhs hrhs).mp
  rw [pair_norm_sq, ← Real.cos_abs θ]
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num) hn)
    (mul_le_mul_of_nonneg_left hu (by norm_num)) 2

def units {h : ℕ} (a : Res h) : ℕ :=
  if ‖(1 : ℂ) + ZMod.stdAddChar a‖ ≤ 4/5 then 9
  else if ‖(1 : ℂ) + ZMod.stdAddChar a‖ ≤ 2*rho then 1 else 0

def totalUnits (h : ℕ) (z : Res h) (t j : ℕ) {n : ℕ} (w : Word (2*n)) :=
  ∑ k ∈ range n, units (phaseAt h z t j w k)

private theorem local_units {h : ℕ} (b : ℤ)
    (hc : 2*|b| ≤ (3:ℤ)^(h+1)) :
    price (mark (3^(h+1)) b) ≤ units (h := h) (b : Res h) := by
  let D := (3:ℕ)^(h+1)
  have hc' : 2*|b| ≤ (D:ℤ) := by simpa [D] using hc
  have outer (ho : 37*(3:ℤ)^(h+1) ≤ 100*|b|) :
      ‖(1:ℂ) + ZMod.stdAddChar (b : Res h)‖ ≤ 4/5 := by
    have hh : 37*(D:ℝ) ≤ 100*|(b:ℝ)| := by
      exact_mod_cast (show 37*(D:ℤ) ≤ 100*|b| by simpa [D] using ho)
    have hu := centered_norm b hc' (x := 37*Real.pi/100) (by positivity)
      (by linarith only [Real.pi_pos]) (by
        linarith only [mul_le_mul_of_nonneg_left hh Real.pi_pos.le])
    have hs : (548:ℝ)/1000 ≤ Real.sin (37*π/200) := by
      refine le_trans ?_ (Real.sin_ge_sub_cube (show 0 ≤ 37*π/200 by positivity))
      have hcub : (37*π/200)^3 ≤ (582/1000:ℝ)^3 :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_d4]) _
      linarith only [hcub,Real.pi_gt_d6]
    refine hu.trans ?_
    rw [show 37*π/100 = 2*(37*π/200) by ring, Real.cos_two_mul_eq_one_sub]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 548/1000) hs 2]
  have inner (hi : 1249*(3:ℤ)^(h+1) ≤ 10000*|b|) :
      ‖(1:ℂ) + ZMod.stdAddChar (b : Res h)‖ ≤ 2*rho := by
    have hh : 1249*(D:ℝ) ≤ 10000*|(b:ℝ)| := by
      exact_mod_cast (show 1249*(D:ℤ) ≤ 10000*|b| by simpa [D] using hi)
    exact centered_norm b hc' (x := 1249*Real.pi/10000) (by positivity)
      (by linarith only [Real.pi_pos])
      (by linarith only [mul_le_mul_of_nonneg_left hh Real.pi_pos.le])
  unfold mark units
  by_cases h0 : 10000*|b| < 1249*(3:ℤ)^(h+1)
  · rw [if_pos h0]
    exact Nat.zero_le _
  rw [if_neg h0,if_pos (inner (le_of_not_gt h0))]
  by_cases ht : 37*(3:ℤ)^(h+1) ≤ 100*|b|
  · rw [if_pos (outer ht)]
    split_ifs <;> decide
  · have h1 := le_abs_self b
    have h2 := neg_abs_le b
    rw [if_neg (show ¬ 100*b ≥ 37*(3:ℤ)^(h+1) by omega),
        if_neg (show ¬ 100*b ≤ -(37*(3:ℤ)^(h+1)) by omega)]
    split_ifs <;> decide

private theorem scale_mark {x y d : ℤ} (hy : 0 < y) :
    mark (y*d) (y*x) = mark d x := by
  unfold mark
  have hh : 0 ≤ y*x ↔ 0 ≤ x := by
    have h : y*0 ≤ y*x ↔ (0:ℤ) ≤ x := mul_le_mul_iff_right₀ hy
    rwa [mul_zero] at h
  rw [abs_mul,abs_of_pos hy,mul_left_comm (10000:ℤ),mul_left_comm (1249:ℤ),
    mul_left_comm (100:ℤ),mul_left_comm (37:ℤ),← mul_neg]
  simp only [ge_iff_le,hh,mul_lt_mul_iff_right₀ hy,mul_le_mul_iff_right₀ hy]

theorem red_marked {h i j n : ℕ} (z : Res h) (hij : i+j=h)
    (t : ℕ) (w : Word (2*n)) :
    marked (3^(i+1)) (red z t j (pc w)) n ≤ totalUnits h z t j w := by
  unfold marked totalUnits
  refine sum_le_sum ?_
  intro k _
  have hx := local_units (phaseLift z t j (pc w) k) (phaseLift_centered z t j (pc w) k)
  rw [phaseLift_cast,← red_mul z (show j ≤ h by omega),
    show (3:ℤ)^(h+1) = 3^j * 3^(i+1) by rw [← pow_add,show j+(i+1)=h+1 by omega],
    scale_mark (by positivity)] at hx
  simpa only [pairPhase,sum_pc,phaseAt] using hx

private theorem theta_bound : (1+rho)/2 ≤ (96205:ℝ)/100000 := by
  have ht : (1949:ℝ)/10000 ≤ Real.sin (1249*π/20000) := by
    refine le_trans ?_ (Real.sin_ge_sub_cube (show 0 ≤ 1249*π/20000 by positivity))
    have hc : (1249*π/20000)^3 ≤ (1962/10000:ℝ)^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_d4]) _
    linarith only [hc, Real.pi_gt_d6]
  unfold rho
  rw [show 1249*π/10000 = 2*(1249*π/20000) by ring, Real.cos_two_mul_eq_one_sub]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1949/10000) ht 2]

private def theta : ℝ := 96205 / 100000

private theorem quota_outer : theta^984 ≤ 1 / (8 * (20:ℝ)^12) := by
  have h24 : theta^24 ≤ (39514:ℝ)/100000 := by norm_num [theta]
  calc
    theta^984 = (theta^24)^41 := pow_mul theta 24 41
    _ ≤ ((39514:ℝ)/100000)^41 :=
      pow_le_pow_left₀ (by unfold theta; positivity) h24 41
    _ ≤ 1 / (8 * (20:ℝ)^12) := by norm_num

/-- Conditional mean at most one for the charge of a single pair. -/
private def charge {h : ℕ} (a : Res h) (c : ℕ) :=
  damp a c * (theta⁻¹)^(units a)

private theorem charge_nonneg {h : ℕ} (a : Res h) (c : ℕ) : 0 ≤ charge a c :=
  mul_nonneg (damp_nonneg _ _) (by unfold theta; positivity)

private theorem charge_mean {h : ℕ} (a : Res h) :
    charge a 0 + 2 * charge a 1 + charge a 2 ≤ 4 := by
  let x := ‖(1 : ℂ) + ZMod.stdAddChar a‖
  have ht : 0 < theta := by norm_num [theta]
  have h₀ : damp a 0 = 1 := by simp [damp]
  have h₁ : damp a 1 = x / 2 := by simp [damp,x]
  have h₂ : damp a 2 = 1 := by simp [damp]
  have hmean : 2 + x ≤ 4 * theta^(units a) := by
    change 2 + x ≤ 4 * theta^(if x ≤ 4/5 then 9 else if x ≤ 2*rho then 1 else 0)
    split_ifs with h1 h2
    · exact (show 2+x ≤ 14/5 by linarith only [h1]).trans (by norm_num [theta])
    · rw [pow_one]
      unfold theta
      linarith only [theta_bound,h2]
    · rw [pow_zero]
      linarith only [h₁,damp_le_one a 1]
  unfold charge
  rw [h₀,h₁,h₂,inv_pow]
  calc
    _ = (2+x) / theta^(units a) := by rw [div_eq_mul_inv (2+x)]; ring
    _ ≤ 4 := (div_le_iff₀ (by positivity)).mpr hmean

private def pathSum {h : ℕ} (z : Res h) (t j n : ℕ)
    (A : Res h → ℕ → ℝ) (F : ℕ → ℝ) : ℝ :=
  ∑ w : Word (2*n), (∏ k ∈ range n, A (phaseAt h z t j w k) (pc w k)) * F (wt w)

private theorem pathSum_zero {h : ℕ} (z : Res h) (t j : ℕ)
    (A : Res h → ℕ → ℝ) (F : ℕ → ℝ) :
    pathSum z t j 0 A F = F 0 := by
  simp [pathSum, wt, Word, Fintype.card_fun]

private theorem pathSum_step {h : ℕ} (z : Res h) (t j n : ℕ)
    (A : Res h → ℕ → ℝ) (F : ℕ → ℝ) :
    let b := z * 3^j * 2^(t-2)
    pathSum z t j (n+1) A F =
      A b 0 * pathSum z (t-2) j n A F +
      2 * A b 1 * pathSum z (t-2) (j+1) n A (fun r => F (1+r)) +
      A b 2 * pathSum z (t-2) (j+2) n A (fun r => F (2+r)) := by
  dsimp only
  unfold pathSum
  -- Match the dependent word length in sum_pairs and give its summand explicitly.
  rw [Nat.mul_succ 2 n]
  refine (sum_pairs (2*n) (fun w : Word (2*n+2) =>
    (∏ k ∈ range (n+1), A (phaseAt h z t j w k) (pc w k)) * F (wt w))).trans ?_
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro w _
  simp only [prod_range_succ', phaseAt_zero, pc_head, phaseAt_succ, pc_tail, wt_pairCons,
    Bool.toNat_false, Bool.toNat_true, Nat.zero_add, Nat.add_zero, show (1:ℕ)+1=2 by rfl]
  ring

private theorem charge_total (h : ℕ) (z : Res h) (t j n : ℕ) :
    pathSum z t j n charge (fun _ => 1) ≤ 4^n := by
  induction n generalizing t j with
  | zero => simp [pathSum_zero]
  | succ n ih =>
    let b := z * 3^j * 2^(t-2)
    rw [pathSum_step, pow_succ' (4 : ℝ) n]
    refine le_trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (ih (t-2) j) (charge_nonneg b 0))
      (mul_le_mul_of_nonneg_left (ih (t-2) (j+1))
        (mul_nonneg (by norm_num) (charge_nonneg b 1))))
      (mul_le_mul_of_nonneg_left (ih (t-2) (j+2)) (charge_nonneg b 2))) ?_
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (charge_mean b) (by positivity)


theorem many_units_at (J h : ℕ) (z : Res h) (t j n : ℕ)
    (S : Finset (Word (2*n))) (hs : ∀ w ∈ S, J ≤ totalUnits h z t j w) :
    (∑ w ∈ S, prodDamp h z t j w) ≤ 4^n * ((96205:ℝ)/100000)^J := by
  change _ ≤ 4^n * theta^J
  have hp : 0 < theta := by norm_num [theta]
  have hi : 1 ≤ theta⁻¹ := (one_le_inv₀ hp).mpr (by norm_num [theta])
  rw [← div_le_iff₀ (pow_pos hp J),div_eq_mul_inv,← inv_pow,sum_mul]
  refine le_trans ?_ (charge_total h z t j n)
  unfold pathSum
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun w _ _ => mul_nonneg (prod_nonneg (fun _ _ => charge_nonneg _ _)) zero_le_one))
  refine sum_le_sum ?_
  intro w hw
  rw [mul_one]
  unfold charge
  rw [prod_mul_distrib,product_units]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hi (hs w hw)) (prodDamp_nonneg _ _ _ _ _)

private def eps : ℝ := 1 / (16 * 20^12 * 5922)

private theorem early_small {i : ℕ} (hi : 2^4294 ≤ i) :
    earlyCost i (i/592200) ≤ eps := by
  let L := i/592200
  have ht : geomCut 1 (121/128) (592200*(3/2)) eps ≤ 2^130 := by
    unfold geomCut
    apply Nat.ceil_le.mpr
    norm_num [eps,geom,ConditionalClosure.Reciprocal20.expConstant,Nat.factorial]
  have hl : 2^130 ≤ L := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 592200)).mpr
    exact le_trans (by decide : (2:ℕ)^130 * 592200 ≤ 2^150)
      ((Nat.pow_le_pow_right (by decide) (by decide : 150 ≤ 4294)).trans hi)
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
private theorem forced_small : fraction 1070 984 ≤ eps := by
  norm_num [fraction,eps]

theorem window_length {i : ℕ} (hi : 2^4294 ≤ i) :
    (2^(2*1070-3))^2 ≤ i/(100*(2*2960+1+1)) := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 100*(2*2960+1+1))).mpr
  refine le_trans (Nat.mul_le_mul_left _
    (by decide : 100*(2*2960+1+1) ≤ (2:ℕ)^20)) ?_
  rw [← pow_mul,← pow_add]
  exact hi

private theorem few {i n h t j : ℕ} {z : Res h}
    (hi : 2^4294 ≤ i) (hn : n = 9*i/10)
    (hz : z * 3^h ≠ 0) (hij : i+j=h) (ht : 2*n+2 ≤ t)
    (S : Finset (Word (2*n))) (hw : ∀ w ∈ S, wt w ≤ i)
    (hs : ∀ w ∈ S, lowCount h z t j pairRho w < 2960)
    (hq : ∀ w ∈ S, totalUnits h z t j w < 984) :
    (S.card:ℝ) ≤ 1 / (8 * 20^12) * 4^n := by
  have hmin : 100*(1070+1) ≤ i :=
    (show 100*(1070+1) ≤ (2:ℕ)^20 by decide).trans
      ((Nat.pow_le_pow_right (by decide) (by decide : 20 ≤ 4294)).trans hi)
  have hk : ((2*2960+1+1:ℕ):ℝ) * (earlyCost i (i/592200) + fraction 1070 984) ≤
      1 / (8 * 20^12) := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (early_small hi) forced_small)
      (by positivity)) ?_
    norm_num [eps]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (by positivity : (0:ℝ) ≤ 4^n))
  refine phase_words (M := 2960) (g := 1070) (J := 984)
    ((by decide : 1000 ≤ 100*(1070+1)).trans hmin) hmin (by decide) (window_length hi) hn S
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
    ∀ i n h : ℕ, 2^4294 ≤ i → n = 9*i/10 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        (20:ℝ)^12 * (∑ w ∈ S, prodDamp h z t j w) ≤ 4^n / 2 := by
  intro i n h hi hn z hz t j hij ht S hw
  let p := fun w : Word (2*n) => lowCount h z t j pairRho w < 2960
  let q := fun w : Word (2*n) => totalUnits h z t j w < 984
  let F := fun w : Word (2*n) => prodDamp h z t j w
  let U := S.filter p
  have ha : (∑ w ∈ S.filter (fun w => ¬ p w), F w) ≤ 4^n * (1 / (4 * 20^12)) :=
    (sum_prodDamp_many h z t j n 2960 pairRho_nonneg pairRho_lt_one.le _
      (fun _ h' => le_of_not_gt (mem_filter.mp h').2)).trans
        (mul_le_mul_of_nonneg_left Trimmed.Optimized.quota (by positivity))
  have hb : (∑ w ∈ U.filter (fun w => ¬ q w), F w) ≤ 4^n * (1 / (8 * 20^12)) :=
    (many_units_at 984 h z t j n _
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
    0 ≤ total (2^4294) ∧ ∀ t : ℕ, 1 ≤ t →
      (t:ℝ)^9 * err t ≤ total (2^4294) * (2:ℝ)^t := by
  refine Effective.joint_bound_from 9 (Trimmed.Optimized.price (2^4294)) ?_
  exact Effective.coeff_of_attenuation 12 (2^4294)
    (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) attenuation

end CollatzDeltaOne.Positive.TowardOne.Window
end
