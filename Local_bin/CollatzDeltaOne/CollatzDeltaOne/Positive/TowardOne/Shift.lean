import CollatzDeltaOne.Positive.TowardOne.Contraction
import CollatzDeltaOne.Positive.Windows.Energy
import CollatzDeltaOne.Positive.Windows.Rate
import CollatzDeltaOne.Positive.Trimmed.Optimized.CrossEarly

/-!
Use the initial period modulo sixteen before lifting. The remaining
101 pairs are averaged with the separated-cosine bound. The regular
band, large-length histogram and rate are those of Windows.Shorter.
-/

noncomputable section
namespace CollatzDeltaOne.Positive.TowardOne.Shift
open CollatzDeltaOne.Positive.Windows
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
open CollatzDeltaOne.Positive.Effective

private def allowance : ℝ := 1 / (200 * 5^10)

private theorem early_small {i : ℕ} (hi : 2^428 ≤ i) :
    earlyCost i (i/4145400) ≤ allowance := by
  let L := i/4145400
  have ht : geomCut 1 (121/128) (4145400*(3/2)) allowance ≤ 2^130 := by
    unfold geomCut
    apply Nat.ceil_le.mpr
    norm_num [allowance,geom,ConditionalClosure.Reciprocal20.expConstant,Nat.factorial]
  have hl : 2^130 ≤ L := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4145400)).mpr
    exact le_trans (by decide : (2:ℕ)^130 * 4145400 ≤ 2^152)
      ((Nat.pow_le_pow_right (by decide) (by decide : 152 ≤ 428)).trans hi)
  have he := geom_small 1 (by norm_num : (0:ℝ) < 121/128) (by norm_num)
    (by norm_num : (0:ℝ) ≤ 4145400*(3/2)) (by unfold allowance; positivity : 0 < allowance)
    L (ht.trans hl)
  have hu : (i:ℝ)+1 ≤ 4145400*((L:ℝ)+1) := by
    have hh : i < (L+1)*4145400 := (Nat.div_lt_iff_lt_mul
      (by decide : 0 < 4145400)).mp (Nat.lt_succ_self L)
    rw [mul_comm]
    exact_mod_cast (show i+1 ≤ (L+1)*4145400 from hh)
  rw [pow_one,mul_right_comm (4145400:ℝ) (3/2)] at he
  refine le_trans ?_ he
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by norm_num)) (by positivity)

set_option exponentiation.threshold 1400 in
private theorem average_small : fanCost 103 ≤ 97 / (200 * 5^10) := by
  norm_num [fanCost]

theorem window_length {i : ℕ} (hi : 2^428 ≤ i) :
    (2^(2*103-3))^2 ≤ i/(700*(2*2960+1+1)) := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 700*(2*2960+1+1))).mpr
  refine le_trans (Nat.mul_le_mul_left _
    (by decide : 700*(2*2960+1+1) ≤ (2:ℕ)^22)) ?_
  rw [← pow_mul,← pow_add]
  exact hi

private theorem few {i n h t j : ℕ} {z : Res h}
    (hi : 2^428 ≤ i) (hn : n = 199*i/250)
    (hz : z * 3^h ≠ 0) (hij : i+j=h) (ht : 2*n+2 ≤ t)
    (S : Finset (Word (2*n))) (hw : ∀ w ∈ S, wt w ≤ i)
    (hs : ∀ w ∈ S, lowCount h z t j pairRho w < 2960) :
    (∑ w ∈ S, prodDamp h z t j w) ≤ 98 / (100 * 5^10) * 4^n := by
  have hmin : 2^22 ≤ i :=
    (Nat.pow_le_pow_right (by decide) (by decide : 22 ≤ 428)).trans hi
  have hk : 2 * (earlyCost i (i/4145400) + fanCost 103) ≤ 98 / (100 * 5^10) := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (early_small hi) average_small)
      (by positivity)) ?_
    norm_num [allowance]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (by positivity : (0:ℝ) ≤ 4^n))
  rw [mul_assoc]
  have hfit : 11844*(i/4145400) + 23*(i+1)/29 + (103+1) ≤ n := by omega
  have hwid := window_length hi
  refine branches (r := i) (M := 2960) (g := 103) hfit
    ((show 1 ≤ (2^(2*103-3):ℕ)^2 from Nat.succ_le_of_lt (by positivity)).trans hwid) S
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
    refine origin (r := i) (g := 103) (by decide) hwid T
      (fun w => red z t j (pc w)) (fun w => phaseCarry z t j (pc w))
      (fun _ _ _ he => red_history z t j he)
      (fun w _ => red_chain z hij (pc w) ht)
      (fun w _ => red_centered z hij t (pc w) n) ?_ hu he _
      (fun w _ => prodDamp_le_one h z t j w) (fun w _ _ hv => prod_window z hij t w hv)
    intro w hmem a ha
    exact red_nonzero (n := n) (c := pc w) hz hij t
      (by rw [sum_pc,ones_eq_wt]; exact hw w (hT hmem)) ha

theorem attenuation :
    ∀ i n h : ℕ, 2^428 ≤ i → n = 199*i/250 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        (5:ℝ)^10 * (∑ w ∈ S, prodDamp h z t j w) ≤ (99/100)*4^n := by
  intro i n h hi hn z hz t j hij ht S hw
  let p := fun w : Word (2*n) => lowCount h z t j pairRho w < 2960
  let F := fun w : Word (2*n) => prodDamp h z t j w
  let U := S.filter p
  have ha : (∑ w ∈ S.filter (fun w => ¬ p w), F w) ≤ 4^n * (1 / (100 * 5^10)) :=
    (sum_prodDamp_many h z t j n 2960 pairRho_nonneg pairRho_lt_one.le _
      (fun _ h' => le_of_not_gt (mem_filter.mp h').2)).trans
        (mul_le_mul_of_nonneg_left (Trimmed.Optimized.quota.trans (by norm_num)) (by positivity))
  have hf : (∑ w ∈ U, F w) ≤ 98 / (100 * 5^10) * 4^n :=
    few hi hn hz hij ht U (fun w h' => hw w (mem_filter.mp h').1)
      (fun _ h' => (mem_filter.mp h').2)
  change (5:ℝ)^10 * (∑ w ∈ S, F w) ≤ _
  rw [← sum_filter_add_sum_filter_not S p F]
  refine (mul_le_mul_of_nonneg_left (add_le_add hf ha)
    (by positivity : (0:ℝ) ≤ 5^10)).trans_eq ?_
  ring

def price (R : ℕ) : ℝ := ((R:ℝ)+1)^10 + 100 * Cross.outsideFive 10
def total (R : ℕ) : ℝ :=
  (128:ℝ)^10 * (4 * geom 10 (3/4) + 3*2 * price R)

theorem histogram : 0 ≤ total (2^428) ∧ ∀ t : ℕ, 3^128 ≤ t →
    (t:ℝ)^8 * err t ≤ total (2^428) * (2:ℝ)^t := by
  refine Energy.joint_bound_from 8 (price (2^428)) ?_
  exact Cross.coeff_five 10 (2^428)
    (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) attenuation

private def slope : ℝ := Rate.constant * (128:ℝ)^10 * (3*2)
private def fixedCost : ℝ :=
  Rate.constant * (128:ℝ)^10 *
    (4 * geom 10 (3/4) + 3*2 * (100 * Cross.outsideFive 10)) +
  Rate.constant * geom 8 (99/100)

set_option exponentiation.threshold 650 in
private theorem scalar_bounds :
    fixedCost ≤ (2:ℝ)^600 ∧ slope * (129/128)^10 + 1 ≤ 25 * (2:ℝ)^158 := by
  have f₁₀ : Nat.factorial 10 = 3628800 := by decide
  have f₈ : Nat.factorial 8 = 40320 := by decide
  have e₁₀ : ConditionalClosure.Reciprocal20.expConstant 10 = (2:ℝ)^10 * 3628800 := by
    rw [ConditionalClosure.Reciprocal20.expConstant, f₁₀, Nat.cast_ofNat]
  have e₈ : ConditionalClosure.Reciprocal20.expConstant 8 = (2:ℝ)^8 * 40320 := by
    rw [ConditionalClosure.Reciprocal20.expConstant, f₈, Nat.cast_ofNat]
  norm_num [fixedCost, slope, Rate.constant, Cross.outsideFive, geom, e₁₀, e₈]

private theorem separated (R : ℕ) (hr : 128 ≤ (R:ℝ)) (he : (2:ℝ)^600 ≤ (R:ℝ)^10) :
    Rate.constant * total R + Rate.constant * geom 8 (99/100) ≤
      25 * (2:ℝ)^158 * (R:ℝ)^10 := by
  have hu : 0 ≤ slope := by unfold slope Rate.constant; positivity
  have hx : (R:ℝ)+1 ≤ (129/128)*(R:ℝ) := by linarith only [hr]
  calc
    _ = slope * ((R:ℝ)+1)^10 + fixedCost := by
      unfold slope fixedCost total price
      ring
    _ ≤ slope * ((129/128)*(R:ℝ))^10 + (R:ℝ)^10 :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 10) hu)
        (scalar_bounds.1.trans he)
    _ = (slope * (129/128)^10 + 1) * (R:ℝ)^10 := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right scalar_bounds.2 (by positivity)

private theorem convert_cost (n d : ℕ) (hn : 7 ≤ n) (hl : 600 ≤ n*10)
    (he : 158 + n*10 ≤ d*6) :
    Rate.constant * total (2^n) + Rate.constant * geom 8 (99/100) ≤
      25 * (((2^d:ℕ):ℝ))^6 := by
  have h : (1:ℝ) ≤ 2 := by norm_num
  have hr : 128 ≤ (((2^n:ℕ):ℝ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact (show (128:ℝ) ≤ 2^7 by norm_num).trans (pow_le_pow_right₀ h hn)
  have hp : (2:ℝ)^600 ≤ (((2^n:ℕ):ℝ))^10 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    exact pow_le_pow_right₀ h hl
  refine (separated _ hr hp).trans ?_
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul (2:ℝ) n 10,
    ← pow_mul (2:ℝ) d 6, mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h he) (by norm_num)

theorem sixth_budget : Rate.constant * total (2^428) + Rate.constant * geom 8 (99/100) ≤
    25 * (((2^740:ℕ):ℝ))^6 :=
  convert_cost 428 740 (by decide) (by decide) (by decide)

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


end CollatzDeltaOne.Positive.TowardOne.Shift
end
