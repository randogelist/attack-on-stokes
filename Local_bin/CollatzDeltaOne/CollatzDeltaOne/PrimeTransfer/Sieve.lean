import Mathlib

/-!
The finite Richert inequality and the limiting constants in §7.
The distribution estimates for the late rough numbers and their weighted
prime divisors are hypotheses of `transfer`. No distribution theorem for
Collatz labels is assumed elsewhere in this file.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Sieve

open Filter MeasureTheory
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1600000

def α₀ : ℝ := 4 / 25
def β₀ : ℝ := 17 / 50
def weight (t : ℝ) : ℝ := (1 - t / β₀) / (4 - 1 / β₀)
def lower : ℝ := 2 * Real.log (17 / 8)
def upper : ℝ := 4 * (1 + (∫ t in (2:ℝ)..(17/8), Real.log (t - 1) / t))

theorem lower_gt_three_halves : (3:ℝ) / 2 < lower := by
  have he : Real.exp 3 < (17/8:ℝ)^4 := by
    calc
      Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (2.72:ℝ)^3 :=
        pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
      _ < _ := by norm_num
  have hl := (Real.lt_log_iff_exp_lt (by positivity : 0 < (17/8:ℝ)^4)).mpr he
  rw [Real.log_pow] at hl
  norm_num at hl
  unfold lower
  linarith only [hl]

/-! Finite penalty at a finite cutoff. The positive part is zero
for primes at or above the upper threshold. -/

def reserve (X : ℝ) : ℝ := 4 - Real.log (2*X) / (β₀ * Real.log X)

def charge (X : ℝ) (n : ℕ) : ℝ :=
  (∑ p ∈ n.primeFactors, max (1 - Real.log p / (β₀ * Real.log X)) 0) / reserve X

theorem reserve_pos {X : ℝ} (hX : 8 ≤ X) : 0 < reserve X := by
  have hp : 0 < X := by linarith
  have hl : 0 < Real.log X := Real.log_pos (by linarith)
  have he := Real.log_le_log (by norm_num : (0:ℝ) < 2^3)
    ((by norm_num : (2:ℝ)^3 ≤ 8).trans hX)
  rw [Real.log_pow] at he
  norm_num at he
  unfold reserve β₀
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne', sub_pos, div_lt_iff₀ (by positivity)]
  linarith only [hl, he]

theorem charge_nonneg {X : ℝ} (hX : 8 ≤ X) (n : ℕ) : 0 ≤ charge X n :=
  div_nonneg (Finset.sum_nonneg fun _ _ => le_max_right _ _) (reserve_pos hX).le

theorem four_factors {X : ℝ} {n : ℕ} (hX : 8 ≤ X)
    (hs : Squarefree n) (hn : (n:ℝ) ≤ 2*X) (hk : 4 ≤ n.primeFactors.card) :
    1 ≤ charge X n := by
  have hl : 0 < Real.log X := Real.log_pos (by linarith)
  have hd : 0 < β₀ * Real.log X := by unfold β₀; positivity
  have hp : ∀ p ∈ n.primeFactors, (p:ℝ) ≠ 0 := by
    intro p h
    exact (Nat.cast_pos.mpr (Nat.pos_of_mem_primeFactors h) : (0:ℝ) < p).ne'
  have he := Real.log_prod (f := fun p : ℕ => (p:ℝ)) hp
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs] at he
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero)) hn
  unfold charge
  rw [le_div_iff₀ (reserve_pos hX), one_mul]
  calc
    reserve X ≤ (n.primeFactors.card:ℝ) - Real.log n / (β₀ * Real.log X) :=
      sub_le_sub (by exact_mod_cast hk) (div_le_div_of_nonneg_right hlog hd.le)
    _ = ∑ p ∈ n.primeFactors, (1 - Real.log p / (β₀ * Real.log X)) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← he]
      simp
    _ ≤ _ := Finset.sum_le_sum fun _ _ => le_max_left _ _

def sample (A : Finset ℕ) : Finset ℕ := A.filter fun n => n.primeFactors.card ≤ 3

theorem finite_sample {X : ℝ} (hX : 8 ≤ X) (A : Finset ℕ)
    (ha : ∀ n ∈ A, Squarefree n ∧ (n:ℝ) ≤ 2*X) :
    (A.card:ℝ) - (∑ n ∈ A, charge X n) ≤ ((sample A).card:ℝ) := by
  calc
    _ = ∑ n ∈ A, (1 - charge X n) := by rw [Finset.sum_sub_distrib]; simp
    _ ≤ ∑ n ∈ A, if n.primeFactors.card ≤ 3 then (1:ℝ) else 0 := by
      refine Finset.sum_le_sum ?_
      intro n hn
      split_ifs with h
      · exact sub_le_self _ (charge_nonneg hX n)
      · exact sub_nonpos.mpr (four_factors hX (ha n hn).1 (ha n hn).2 (by omega))
    _ = _ := by
      unfold sample
      rw [← Finset.sum_filter]
      simp

/-! Reflection gives the cost exactly, and also a lower bound for
every continuous penalty valid on four-factor profiles. -/

def kernel (w : ℝ → ℝ) (t : ℝ) : ℝ := 2 * w t / (t * (1/2 - t))
def cost (w : ℝ → ℝ) : ℝ := ∫ t in α₀..β₀, kernel w t

theorem reflection (t : ℝ) : weight t + weight (1/2 - t) = 1/2 := by
  unfold weight β₀
  ring

private theorem ordered : α₀ ≤ β₀ := by norm_num [α₀, β₀]

private theorem inside {t : ℝ} (ht : t ∈ Set.Icc α₀ β₀) :
    0 < t ∧ 0 < 1/2 - t := by
  have ha := ht.1
  have hb := ht.2
  unfold α₀ at ha
  unfold β₀ at hb
  constructor <;> linarith

private theorem kernel_cont {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc α₀ β₀)) :
    ContinuousOn (kernel w) (Set.Icc α₀ β₀) := by
  unfold kernel
  refine (continuousOn_const.mul hw).div
    (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_
  intro t ht
  exact (mul_pos (inside ht).1 (inside ht).2).ne'

private theorem double_integral {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc α₀ β₀)) :
    (∫ t in α₀..β₀, g t + g (1/2 - t)) = 2 * ∫ t in α₀..β₀, g t := by
  have ha : 1/2 - α₀ = β₀ := by norm_num [α₀, β₀]
  have hb : 1/2 - β₀ = α₀ := by norm_num [α₀, β₀]
  have h : IntervalIntegrable g volume α₀ β₀ := hg.intervalIntegrable_of_Icc ordered
  have h' := (h.comp_sub_left (1/2)).symm
  rw [ha, hb] at h'
  rw [intervalIntegral.integral_add h h', intervalIntegral.integral_comp_sub_left g,
    ha, hb, two_mul]

private theorem weight_cont : ContinuousOn weight (Set.Icc α₀ β₀) := by
  unfold weight β₀
  fun_prop (disch := norm_num)

private theorem pair_kernel (w : ℝ → ℝ) (t : ℝ) :
    kernel w t + kernel w (1/2 - t) =
      2 * (w t + w (1/2 - t)) / (t * (1/2 - t)) := by
  unfold kernel
  rw [sub_sub_cancel, mul_comm (1/2 - t) t, ← add_div, mul_add]

private theorem pair_algebra {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hs : x + y = 1/2) :
    2 * (1/2) / (x*y) = 2 * (1/x) + 2 * (1/y) := by
  field_simp
  <;> linarith only [hs]

theorem cost_weight : cost weight = lower := by
  let g : ℝ → ℝ := fun t => 2 * (1 / t)
  have hg : ContinuousOn g (Set.Icc α₀ β₀) := by
    refine continuousOn_const.mul (continuousOn_const.div continuousOn_id ?_)
    exact fun _ ht => (inside ht).1.ne'
  have hpair : (∫ t in α₀..β₀, kernel weight t + kernel weight (1/2 - t)) =
      ∫ t in α₀..β₀, g t + g (1/2 - t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le ordered] at ht
    obtain ⟨ha,hb⟩ := inside ht
    change kernel weight t + kernel weight (1/2 - t) = g t + g (1/2 - t)
    rw [pair_kernel, reflection]
    exact pair_algebra ha hb (by ring)
  rw [double_integral (kernel_cont weight_cont), double_integral hg] at hpair
  have hval : (∫ t in α₀..β₀, g t) = lower := by
    unfold g lower
    rw [intervalIntegral.integral_const_mul,
      integral_one_div_of_pos (by norm_num [α₀] : 0 < α₀) (by norm_num [β₀] : 0 < β₀),
      show β₀ / α₀ = 17/8 by norm_num [α₀, β₀]]
  rw [hval] at hpair
  unfold cost
  linarith only [hpair]

private theorem reflected_cont {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc α₀ β₀)) :
    ContinuousOn (fun t => g t + g (1/2 - t)) (Set.Icc α₀ β₀) := by
  have hr : ContinuousOn (fun t : ℝ => 1/2 - t) (Set.Icc α₀ β₀) :=
    continuousOn_const.sub continuousOn_id
  refine hg.add (hg.comp hr ?_)
  intro t ht
  change 1/2 - t ∈ Set.Icc α₀ β₀
  obtain ⟨hl,hu⟩ := ht
  unfold α₀ at hl
  unfold β₀ at hu
  unfold α₀ β₀
  constructor <;> linarith

theorem optimal {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc α₀ β₀))
    (hfour : ∀ t ∈ Set.Icc α₀ β₀, 1 ≤ w t + w t + w (1/2 - t) + w (1/2 - t)) :
    lower ≤ cost w := by
  have hi : (∫ t in α₀..β₀, kernel weight t + kernel weight (1/2 - t)) ≤
      ∫ t in α₀..β₀, kernel w t + kernel w (1/2 - t) := by
    refine intervalIntegral.integral_mono_on ordered
      ((reflected_cont (kernel_cont weight_cont)).intervalIntegrable_of_Icc ordered)
      ((reflected_cont (kernel_cont hw)).intervalIntegrable_of_Icc ordered) ?_
    intro t ht
    rw [pair_kernel, pair_kernel, reflection]
    exact div_le_div_of_nonneg_right (by linarith only [hfour t ht])
      (mul_pos (inside ht).1 (inside ht).2).le
  rw [double_integral (kernel_cont weight_cont), double_integral (kernel_cont hw)] at hi
  rw [← cost_weight]
  unfold cost
  linarith only [hi]

/-! Transfer. The input A m is the late, rough, squarefree subset
at X = 2^m before restricting its number of prime factors. -/

def X (m : ℕ) : ℝ := 2^m
def scale (m : ℕ) : ℝ := Real.log (X m) / X m
def rough (A : ℕ → Finset ℕ) (m : ℕ) : ℝ := scale m * ((A m).card:ℝ)
def penalty (A : ℕ → Finset ℕ) (m : ℕ) : ℝ :=
  scale m * ∑ n ∈ A m, charge (X m) n
def V (A : ℕ → Finset ℕ) (m : ℕ) : ℝ := scale m * ((sample (A m)).card:ℝ)

def Shell (A : ℕ → Finset ℕ) : Prop :=
  ∀ᶠ m in atTop, ∀ n ∈ A m, Squarefree n ∧ (n:ℝ) ≤ 2 * X m

/-- External estimates after letting the sieve level approach one half. -/
structure Estimates (A : ℕ → Finset ℕ) (b : ℝ) : Prop where
  roughLower : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
    4 * Real.log (17/8) * b - ε ≤ rough A m
  roughUpper : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, rough A m ≤ upper * b + ε
  chargeUpper : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, penalty A m ≤ cost weight * b + ε

private theorem scale_nonneg (m : ℕ) : 0 ≤ scale m := by
  have h : 1 ≤ X m := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  exact div_nonneg (Real.log_nonneg h) (zero_le_one.trans h)

theorem sandwich {A : ℕ → Finset ℕ} (h : Shell A) :
    ∀ᶠ m in atTop, rough A m - penalty A m ≤ V A m ∧ V A m ≤ rough A m := by
  filter_upwards [h, eventually_ge_atTop (3:ℕ)] with m hm h3
  have hx : 8 ≤ X m :=
    (by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h3)
  constructor
  · unfold rough penalty V
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (finite_sample hx (A m) hm) (scale_nonneg m)
  · exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Finset.card_le_card (show sample (A m) ⊆ A m from
        Finset.filter_subset _ _))) (scale_nonneg m)

theorem transfer {A : ℕ → Finset ℕ} {b : ℝ} (h : Shell A) (e : Estimates A b) :
    lower * b ≤ liminf (V A) atTop ∧
    liminf (V A) atTop ≤ limsup (V A) atTop ∧
    limsup (V A) atTop ≤ upper * b := by
  have lo : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, lower * b - ε ≤ V A m := by
    intro ε hε
    filter_upwards [sandwich h, e.roughLower (ε/2) (by positivity),
      e.chargeUpper (ε/2) (by positivity)] with m hm hr hp
    rw [cost_weight] at hp
    unfold lower at hp ⊢
    linarith only [hm.1, hr, hp]
  have hi : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, V A m ≤ upper * b + ε := by
    intro ε hε
    filter_upwards [sandwich h, e.roughUpper ε hε] with m hm hr
    exact hm.2.trans hr
  have hL : IsBoundedUnder (· ≥ ·) atTop (V A) := ⟨_, lo 1 zero_lt_one⟩
  have hU : IsBoundedUnder (· ≤ ·) atTop (V A) := ⟨_, hi 1 zero_lt_one⟩
  refine ⟨?_, liminf_le_limsup hU hL, ?_⟩
  · by_contra! hlt
    let ε := (lower*b - liminf (V A) atTop)/2
    have he : 0 < ε := half_pos (sub_pos.mpr hlt)
    have ht := le_liminf_of_le hU.isCoboundedUnder_ge (lo ε he)
    unfold ε at ht
    linarith only [hlt, ht]
  · by_contra! hlt
    let ε := (limsup (V A) atTop - upper*b)/2
    have he : 0 < ε := half_pos (sub_pos.mpr hlt)
    have ht := limsup_le_of_le hL.isCoboundedUnder_le (hi ε he)
    unfold ε at ht
    linarith only [hlt, ht]

theorem zero_iff {A : ℕ → Finset ℕ} {b : ℝ} (hb : 0 ≤ b)
    (h : Shell A) (e : Estimates A b) :
    liminf (V A) atTop = 0 ↔ b = 0 := by
  obtain ⟨hl, hm, hu⟩ := transfer h e
  constructor
  · intro hz
    by_contra hne
    have hp : 0 < lower := lt_trans (by norm_num) lower_gt_three_halves
    exact (mul_pos hp (lt_of_le_of_ne hb (Ne.symm hne))).not_ge (hl.trans_eq hz)
  · rintro rfl
    simp only [mul_zero] at hl hu
    exact le_antisymm (hm.trans hu) hl

#print axioms finite_sample
#print axioms lower_gt_three_halves
#print axioms cost_weight
#print axioms optimal
#print axioms transfer
#print axioms zero_iff

end CollatzDeltaOne.PrimeTransfer.Sieve
end
