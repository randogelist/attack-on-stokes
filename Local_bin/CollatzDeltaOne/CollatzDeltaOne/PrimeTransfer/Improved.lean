import CollatzDeltaOne.Positive.Windows.main
import CollatzDeltaOne.PrimeTransfer.Component.LayerBank

/-!
The four-lift argument with 91 pairs and 1,554 low factors.
The old quota implies the new one by comparing fortieth powers.
Shorter origin blocks allow the ninth-moment cost to start at
17 times 2^377. The median argument then starts at 100 times 2^716.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Improved
open CollatzDeltaOne.Positive CollatzDeltaOne.Positive.Windows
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

private def allowance : ℝ := 1 / (2000 * 5^9)

private theorem early_small {i : ℕ} (hi : 17*2^377 ≤ i) :
    earlyCost i (i/8708000) ≤ allowance := by
  let L := i/8708000
  have ht : geomCut 1 (121/128) (8708000*(3/2)) allowance ≤ 2^130 := by
    unfold geomCut
    apply Nat.ceil_le.mpr
    norm_num [allowance,geom,ConditionalClosure.Reciprocal20.expConstant,Nat.factorial]
  have hl : 2^130 ≤ L := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 8708000)).mpr
    exact le_trans (by decide : (2:ℕ)^130 * 8708000 ≤ 2^154)
      ((by decide : (2:ℕ)^154 ≤ 17*2^377).trans hi)
  have he := geom_small 1 (by norm_num : (0:ℝ) < 121/128) (by norm_num)
    (by norm_num : (0:ℝ) ≤ 8708000*(3/2)) (by unfold allowance; positivity : 0 < allowance)
    L (ht.trans hl)
  have hu : (i:ℝ)+1 ≤ 8708000*((L:ℝ)+1) := by
    have hh : i < (L+1)*8708000 := (Nat.div_lt_iff_lt_mul
      (by decide : 0 < 8708000)).mp (Nat.lt_succ_self L)
    rw [mul_comm]
    exact_mod_cast (show i+1 ≤ (L+1)*8708000 from hh)
  rw [pow_one,mul_right_comm (8708000:ℝ) (3/2)] at he
  refine le_trans ?_ he
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by norm_num)) (by positivity)

set_option exponentiation.threshold 1400 in
private theorem average_small : fanCost 91 ≤ 8581 / (10000 * 5^9) := by
  norm_num [fanCost]

theorem window_length {i : ℕ} (hi : 17*2^377 ≤ i) :
    (2^(2*91-3))^2 ≤ i/(2800*(2*1554+1+1)) := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2800*(2*1554+1+1))).mpr
  exact le_trans
    (by decide : ((2:ℕ)^(2*91-3))^2 * (2800*(2*1554+1+1)) ≤ 17*2^377) hi

private theorem few {i n h t j : ℕ} {z : Res h}
    (hi : 17*2^377 ≤ i) (hn : n = 199*i/250)
    (hz : z * 3^h ≠ 0) (hij : i+j=h) (ht : 2*n+2 ≤ t)
    (S : Finset (Word (2*n))) (hw : ∀ w ∈ S, wt w ≤ i)
    (hs : ∀ w ∈ S, lowCount h z t j pairRho w < 1554) :
    (∑ w ∈ S, prodDamp h z t j w) ≤ 982 / (1000 * 5^9) * 4^n := by
  have hmin : 2^24 ≤ i :=
    (by decide : (2:ℕ)^24 ≤ 17*2^377).trans hi
  have hk : (8/7) * (earlyCost i (i/8708000) + fanCost 91) ≤ 982 / (1000 * 5^9) := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (early_small hi) average_small)
      (by positivity)) ?_
    norm_num [allowance]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (by positivity : (0:ℝ) ≤ 4^n))
  rw [mul_assoc]
  have hfit : 24880*(i/8708000) + 23*(i+1)/29 + (91+1) ≤ n := by omega
  have hwid := window_length hi
  refine CollatzDeltaOne.Positive.Windows.Origins.branches (r := i) (M := 1554) (g := 91) hfit
    ((show 1 ≤ (2^(2*91-3):ℕ)^2 from Nat.succ_le_of_lt (by positivity)).trans hwid) S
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
    refine origin (r := i) (g := 91) (by decide) hwid T
      (fun w => red z t j (pc w)) (fun w => phaseCarry z t j (pc w))
      (fun _ _ _ he => red_history z t j he)
      (fun w _ => red_chain z hij (pc w) ht)
      (fun w _ => red_centered z hij t (pc w) n) ?_ hu he _
      (fun w _ => prodDamp_le_one h z t j w) (fun w _ _ hv => prod_window z hij t w hv)
    intro w hmem a ha
    exact red_nonzero (n := n) (c := pc w) hz hij t
      (by rw [sum_pc,ones_eq_wt]; exact hw w (hT hmem)) ha

/-- Since 1554 · 40 = 2960 · 21, the existing quota suffices. -/
private theorem quota_small : ((1 + pairRho) / 2)^1554 ≤ 8 / (1000 * (5:ℝ)^9) := by
  let x : ℝ := (1 + pairRho) / 2
  have hx : 0 ≤ x := by unfold x; linarith only [pairRho_nonneg]
  change x^1554 ≤ 8 / (1000 * (5:ℝ)^9)
  apply (pow_le_pow_iff_left₀ (pow_nonneg hx 1554)
    (by positivity : 0 ≤ 8 / (1000 * (5:ℝ)^9)) (by decide : (40:ℕ) ≠ 0)).mp
  calc
    (x^1554)^40 = (x^2960)^21 :=
      (pow_mul x 1554 40).symm.trans (pow_mul x 2960 21)
    _ ≤ (1 / (4 * (20:ℝ)^12))^21 :=
      pow_le_pow_left₀ (pow_nonneg hx _) Trimmed.Optimized.quota _
    _ ≤ _ := by norm_num

theorem attenuation :
    ∀ i n h : ℕ, 17*2^377 ≤ i → n = 199*i/250 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        (5:ℝ)^9 * (∑ w ∈ S, prodDamp h z t j w) ≤ (99/100)*4^n := by
  intro i n h hi hn z hz t j hij ht S hw
  let p := fun w : Word (2*n) => lowCount h z t j pairRho w < 1554
  let F := fun w : Word (2*n) => prodDamp h z t j w
  let U := S.filter p
  have ha : (∑ w ∈ S.filter (fun w => ¬ p w), F w) ≤ 4^n * (8 / (1000 * 5^9)) :=
    (sum_prodDamp_many h z t j n 1554 pairRho_nonneg pairRho_lt_one.le _
      (fun _ h' => le_of_not_gt (mem_filter.mp h').2)).trans
        (mul_le_mul_of_nonneg_left quota_small (by positivity))
  have hf : (∑ w ∈ U, F w) ≤ 982 / (1000 * 5^9) * 4^n :=
    few hi hn hz hij ht U (fun w h' => hw w (mem_filter.mp h').1)
      (fun _ h' => (mem_filter.mp h').2)
  change (5:ℝ)^9 * (∑ w ∈ S, F w) ≤ _
  rw [← sum_filter_add_sum_filter_not S p F]
  refine (mul_le_mul_of_nonneg_left (add_le_add hf ha)
    (by positivity : (0:ℝ) ≤ 5^9)).trans_eq ?_
  ring

def start : ℕ := 100 * 2^716
def bound : ℝ := floorAt (TowardOne.Median.rank start)

theorem histogram : 0 ≤ Shorter.total (17*2^377) ∧ ∀ t : ℕ, 3^128 ≤ t →
    (t:ℝ)^7 * err t ≤ Shorter.total (17*2^377) * (2:ℝ)^t := by
  refine Energy.joint_bound_from 7 (Shorter.price (17*2^377)) ?_
  exact Trimmed.Optimized.Cross.coeff_five 9 (17*2^377)
    (by decide) attenuation

private def slope : ℝ := Rate.constant * (128:ℝ)^9 * (3*2)
private def fixedCost : ℝ :=
  Rate.constant * (128:ℝ)^9 *
    (4 * geom 9 (3/4) + 3*2 * (100 * Trimmed.Optimized.Cross.outsideFive 9)) +
  Rate.constant * geom 7 (99/100)

set_option exponentiation.threshold 650 in
private theorem scalar_bounds :
    fixedCost ≤ (2:ℝ)^600 ∧ slope * (129/128)^9 + 1 ≤ 25 * 9 * (2:ℝ)^147 := by
  have f₉ : Nat.factorial 9 = 362880 := by decide
  have f₇ : Nat.factorial 7 = 5040 := by decide
  have e₉ : ConditionalClosure.Reciprocal20.expConstant 9 = (2:ℝ)^9 * 362880 := by
    rw [ConditionalClosure.Reciprocal20.expConstant, f₉, Nat.cast_ofNat]
  have e₇ : ConditionalClosure.Reciprocal20.expConstant 7 = (2:ℝ)^7 * 5040 := by
    rw [ConditionalClosure.Reciprocal20.expConstant, f₇, Nat.cast_ofNat]
  norm_num [fixedCost, slope, Rate.constant, Trimmed.Optimized.Cross.outsideFive, geom, e₉, e₇]

private theorem separated (R : ℕ) (hr : 128 ≤ (R:ℝ)) (he : (2:ℝ)^600 ≤ (R:ℝ)^9) :
    Rate.constant * Shorter.total R + Rate.constant * geom 7 (99/100) ≤
      25 * 9 * (2:ℝ)^147 * (R:ℝ)^9 := by
  have hu : 0 ≤ slope := by unfold slope Rate.constant; positivity
  have hx : (R:ℝ)+1 ≤ (129/128)*(R:ℝ) := by linarith only [hr]
  calc
    _ = slope * ((R:ℝ)+1)^9 + fixedCost := by
      unfold slope fixedCost Shorter.total Shorter.price
      ring
    _ ≤ slope * ((129/128)*(R:ℝ))^9 + (R:ℝ)^9 :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 9) hu)
        (scalar_bounds.1.trans he)
    _ = (slope * (129/128)^9 + 1) * (R:ℝ)^9 := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right scalar_bounds.2 (by positivity)

set_option exponentiation.threshold 800 in
private theorem convert_cost (R D : ℕ) (hr : 128 ≤ R) (he : 2^600 ≤ R^9)
    (hb : 25 * 9 * 2^147 * R^9 ≤ 25 * D^5) :
    Rate.constant * Shorter.total R + Rate.constant * geom 7 (99/100) ≤
      25 * (D:ℝ)^5 := by
  refine (separated R (by exact_mod_cast hr) (by exact_mod_cast he)).trans ?_
  exact_mod_cast hb

-- 147 + 377·9 + 40 = 716·5, with 9·17^9 ≤ 2^40.
set_option exponentiation.threshold 800 in
theorem fifth_budget :
    Rate.constant * Shorter.total (17*2^377) + Rate.constant * geom 7 (99/100) ≤
      25 * (((2^716:ℕ):ℝ))^5 :=
  convert_cost (17*2^377) (2^716) (by decide) (by decide) (by decide)

private theorem from_fifth {D : ℕ} (hD : 500 ≤ D) (hl : 3^128 ≤ D)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : ∀ t : ℕ, 3^128 ≤ t → (t:ℝ)^7 * err t ≤ A * (2:ℝ)^t)
    (hg : ∀ n : ℕ, ((n:ℝ)+1)^7 * (99/100:ℝ)^n ≤ B)
    (hc : Rate.constant*A + Rate.constant*B ≤ 25*(D:ℝ)^5) :
    Component.Reserve (100*D) ∧
    ∃ δ : ℝ, floorAt (TowardOne.Median.rank (100*D)) ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  have ht : 50000 ≤ 100*D := Nat.mul_le_mul_left 100 hD
  have hs : 0 ≤ Rate.constant := by unfold Rate.constant; positivity
  have hK : 0 ≤ Rate.tailCostAt 4 D A B := by unfold Rate.tailCostAt; positivity
  have hT := le_trans (by decide : 2 ≤ (50000:ℕ)) ht
  have hrate := Rate.linear_rate_at 4 hD hl he hg
  suffices hk : Rate.tailCostAt 4 D A B / ((100*D:ℕ):ℝ) ≤ 1/4 from
    ⟨Component.reserve_of_rate hT hK hk hrate, TowardOne.Median.close_at_rank hT hK hk hrate⟩
  have hp : (0:ℝ) < D := Nat.cast_pos.mpr (by omega)
  rw [Rate.tailCostAt, Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  exact hc.trans_eq (by ring)

private theorem both : Component.Reserve start ∧
    ∃ δ : ℝ, bound ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨ha, he⟩ := histogram
  obtain ⟨hb, hg⟩ := geom_bound 7 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  have hd : 500 ≤ (2:ℕ)^716 := Checked.lower_power (b := 9) (by decide) (by decide)
  have hl : 3^128 ≤ (2:ℕ)^716 := Checked.lower_power (b := 256) (by decide) (by decide)
  exact from_fifth hd hl ha hb he hg fifth_budget

theorem reserve : Component.Reserve start := both.1

theorem density : 0 < bound ∧
    ∃ δ : ℝ, bound ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) :=
  ⟨floorAt_pos _, both.2⟩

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

private theorem binary_to_decimal : 25*(2:ℕ)^716 ≤ 10^217 :=
  blocks 93 28 7 65 21 716 217
    (by decide) (by decide) (by decide) (by decide)

theorem digits_le : TowardOne.Median.rank start ≤ 2*10^217 :=
  half_rank binary_to_decimal

theorem decimal :
    ∃ δ : ℝ, 1 / (10:ℝ)^((10:ℕ)^((10:ℕ)^217)) < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) :=
  Checked.decimal_of_digits 217 (TowardOne.Median.rank start) digits_le density.2

private theorem smaller_rank {a b : ℕ} (h : a < b) :
    TowardOne.Median.rank (100*a) - 1 < TowardOne.Median.rank (100*b) - 1 := by
  unfold TowardOne.Median.rank
  omega

theorem floor_gain {r s : ℕ} (h : r - 1 < s - 1) : floorAt s < floorAt r := by
  have ha : (3:ℕ)^(r-1) < 3^(s-1) := pow_lt_pow_right₀ (by decide) h
  have hb : (2:ℝ)^(2 * 3^(r-1)) < (2:ℝ)^(2 * 3^(s-1)) :=
    pow_lt_pow_right₀ (by norm_num) (Nat.mul_lt_mul_of_pos_left ha (by decide))
  unfold floorAt
  exact div_lt_div_of_pos_right
    (one_div_lt_one_div_of_lt (by positivity)
      (mul_lt_mul_of_pos_left hb (by norm_num))) drift_pos

set_option exponentiation.threshold 800 in
/-- Compare the two floors before instantiating the large exponents. -/
theorem gain : CollatzDeltaOne.Positive.Windows.Shorter.bound < bound :=
  floor_gain (r := TowardOne.Median.rank start) (s := TowardOne.Median.rank Shorter.start)
    (smaller_rank (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (by decide : 716 < (718:ℕ))))

#print axioms attenuation
#print axioms fifth_budget
#print axioms density
#print axioms decimal
#print axioms gain

end CollatzDeltaOne.PrimeTransfer.Improved
end
