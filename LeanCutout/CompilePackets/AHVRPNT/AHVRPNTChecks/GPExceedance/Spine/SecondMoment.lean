import AHVRPNTChecks.GPExceedance.Spine.Transfer
import AHVRPNTChecks.GPExceedance.Spine.Measure

/-! Optional second-moment route. This module is independent of the proof of the prime exceedance identity. -/

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace AHVR.PrimeReconstruction.GPExceedance

/-- Contributions of prime powers whose exponent is at least two. -/
def highCoeff (n : ℕ) : ℂ :=
  if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℂ)

def highSum (k : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (10^(k+1)+1),
    LSeries.term (LSeries.logMul^[k] highCoeff) (center t) n / (k.factorial : ℂ)

/-- W k is (r - 1/2) (3/2)^(-2r) / D_r^(0), r = k+1. -/
def W (k : ℕ) : ℝ :=
  2 * 4^k * (k.factorial : ℝ)^2 / ((2*k).factorial : ℝ)

def Gscaled (k : ℕ) : ℝ :=
  ∫ t : ℝ, weight t * ‖(3/2 : ℂ)^(k+1) * discrepancy k t‖^2

def Qscaled (k : ℕ) : ℝ :=
  ∫ t : ℝ, weight t * ‖(3/2 : ℂ)^(k+1) * highSum k t‖^2

def Y (k : ℕ) : ℝ := W k * (Gscaled k - Qscaled k)

theorem W_pos (k : ℕ) : 0 < W k := by
  unfold W
  positivity

private theorem W_step (k : ℕ) :
    W (k+1) * (2 * (k : ℝ) + 1) = W k * (2 * ((k : ℝ) + 1)) := by
  rw [W, W, show 2*(k+1) = 2*k+1+1 by omega, Nat.factorial_succ (2*k+1),
    Nat.factorial_succ (2*k), Nat.factorial_succ k, pow_succ]
  push_cast
  have hn : ((2*k).factorial : ℝ) ≠ 0 := by positivity
  have h₁ : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : 2 * (k : ℝ) + 1 + 1 ≠ 0 := by positivity
  field_simp <;> ring

theorem W_grows (k : ℕ) : (k : ℝ) + 1 ≤ W k ^ 2 := by
  induction k with
  | zero => norm_num [W]
  | succ k ih =>
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_right _ (show 0 < (2 * (k : ℝ) + 1)^2 by positivity)
    calc
      _ ≤ ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1))^2 := by
        nlinarith only [Nat.cast_nonneg (α := ℝ) k]
      _ ≤ W k ^ 2 * (2 * ((k : ℝ) + 1))^2 :=
        mul_le_mul_of_nonneg_right ih (sq_nonneg _)
      _ = _ := by rw [← mul_pow, ← mul_pow, W_step]

private theorem pole_bdd (k : ℕ) (t : ℝ) : ‖finitePole k t‖ ≤ 2 := by
  have hp : ‖poleTerm k t‖ ≤ 1 := by
    have hz : 1 ≤ ‖center t - 1‖ := by
      refine le_trans ?_ (Complex.re_le_norm (center t - 1))
      norm_num [center]
    rw [poleTerm, norm_div, norm_one, norm_pow]
    exact div_le_self zero_le_one (one_le_pow₀ hz)
  have he := integral_tail_bound k t
  rw [norm_mul, norm_pow, norm_scale] at he
  have hb : 3 * Real.exp (-(Real.log 10 / 2)) ≤ (3/2 : ℝ) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    have hs : Real.exp (Real.log 10 / 2) ^ 2 = 10 := by
      rw [sq, ← Real.exp_add, add_halves, Real.exp_log (by norm_num)]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by nlinarith only [hs, Real.exp_pos (Real.log 10 / 2)])
  have ht : ‖finitePole k t - poleTerm k t‖ ≤ 1 := by
    apply le_of_mul_le_mul_left _ (pow_pos (show (0 : ℝ) < 3/2 by norm_num) (k+1))
    rw [mul_one]
    exact he.trans (pow_le_pow_left₀ (by positivity) hb _)
  have hh := norm_add_le (finitePole k t - poleTerm k t) (poleTerm k t)
  rw [sub_add_cancel] at hh
  linarith

private theorem G_integrable (k : ℕ) :
    Integrable (fun t : ℝ => weight t * ‖(3/2 : ℂ)^(k+1) * discrepancy k t‖^2) volume := by
  let C := (∑ n ∈ Finset.range (10^(k+1)+1), ‖primeTerm k 0 n‖) + 2
  have hd : Continuous (discrepancy k) :=
    (continuous_finitePrime k).sub (continuous_finitePole k)
  have hc : Continuous (fun t => ‖(3/2 : ℂ)^(k+1) * discrepancy k t‖^2) :=
    (continuous_const.mul hd).norm.pow 2
  refine (cauchyWeight_integrable.mul_const ((‖(3/2 : ℂ)^(k+1)‖ * C)^2)).mono'
    (cauchyWeight_integrable.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun t => ?_
  have hw := (cauchyWeight_pos t).le
  have he (n : ℕ) : ‖primeTerm k t n‖ = ‖primeTerm k 0 n‖ := by
    simp only [primeTerm, norm_div, LSeries.norm_term_eq, show (center t).re = 2 by simp [center],
      show (center 0).re = 2 by simp [center]]
  have hb : ‖discrepancy k t‖ ≤ C := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ (pole_bdd k t))
    unfold finitePrime
    refine (norm_sum_le _ _).trans ?_
    exact Finset.sum_le_sum (fun n _ => (he n).le)
  rw [Real.norm_of_nonneg (mul_nonneg hw (sq_nonneg _)), norm_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) 2) hw

/-- Chebyshev's inequality at the critical exponential threshold. -/
theorem L_le_Gscaled (k : ℕ) : L k ≤ Gscaled k := by
  apply integral_mono (cauchyWeight_integrable.indicator (measurableSet_exceed k)) (G_integrable k)
  intro t
  change (exceed k).indicator weight t ≤ weight t * ‖(3/2 : ℂ)^(k+1) * discrepancy k t‖^2
  have hw := (cauchyWeight_pos t).le
  by_cases ht : t ∈ exceed k
  · rw [Set.indicator_of_mem ht, norm_mul, norm_pow, norm_scale]
    change (2/3 : ℝ)^(k+1) < ‖discrepancy k t‖ at ht
    have hh := mul_le_mul_of_nonneg_left ht.le
      (show 0 ≤ (3/2 : ℝ)^(k+1) by positivity)
    rw [← mul_pow, show (3/2 : ℝ) * (2/3) = 1 by norm_num, one_pow] at hh
    exact le_mul_of_one_le_right hw (one_le_pow₀ hh)
  · rw [Set.indicator_of_notMem ht]
    exact mul_nonneg hw (sq_nonneg _)

theorem Qscaled_nonneg (k : ℕ) : 0 ≤ Qscaled k :=
  integral_nonneg fun t => mul_nonneg (cauchyWeight_pos t).le (sq_nonneg _)

/-- Finite upper bound along arbitrarily large orders, including any
subsequence with a finite limit. -/
def BoundedYOften : Prop := ∃ C : ℝ, ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ Y k ≤ C

/-- The higher-prime-power estimate needed in the reverse direction. -/
def HigherPowerBound : Prop := ∃ C : ℝ, ∀ k : ℕ, W k * Qscaled k ≤ C

/-- The forward direction needs a global bound for the weighted prime
moment under RH, with multiplicities allowed. -/
def CriticalMomentBound : Prop :=
  _root_.RiemannHypothesis → ∃ C : ℝ, ∀ k : ℕ, W k * Gscaled k ≤ C

/-- Conditional only on the indicated Q estimate. -/
theorem RH_of_bounded_Y (hQ : HigherPowerBound) (hY : BoundedYOften) :
    _root_.RiemannHypothesis := by
  obtain ⟨A,hA⟩ := hQ
  obtain ⟨B,hB⟩ := hY
  have hlim : Tendsto L atTop (𝓝 (mass shadow)) :=
    mass_limit measurableSet_exceed shadow_open agreement_ae
  have hn : 0 ≤ mass shadow := by
    apply integral_nonneg
    intro t
    by_cases h : t ∈ shadow
    · rw [Set.indicator_of_mem h]
      exact (cauchyWeight_pos t).le
    · rw [Set.indicator_of_notMem h]
      exact le_rfl
  apply shadow_empty_iff.mp
  apply (mass_zero_iff shadow_open).mp
  by_contra he
  have hp := lt_of_le_of_ne hn (Ne.symm he)
  obtain ⟨b,hb,hb'⟩ := exists_between hp
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).1 b hb')
  obtain ⟨M,hM⟩ := exists_nat_gt (((A+B)/b)^2)
  obtain ⟨k,hk,hYk⟩ := hB (max N M)
  have hG : b < Gscaled k :=
    (hN k ((le_max_left _ _).trans hk)).trans_le (L_le_Gscaled k)
  have hlarge : ((A+B)/b)^2 < W k ^ 2 := by
    have hm : (M : ℝ) ≤ k := Nat.cast_le.mpr ((le_max_right _ _).trans hk)
    linarith only [hm, hM, W_grows k]
  have hw : (A+B)/b < W k := by
    by_contra! h
    exact hlarge.not_ge (pow_le_pow_left₀ (W_pos k).le h 2)
  have hx : A+B < W k * Gscaled k :=
    ((div_lt_iff₀ hb).mp hw).trans (mul_lt_mul_of_pos_left hG (W_pos k))
  rw [Y, mul_sub] at hYk
  linarith only [hA k, hYk, hx]

/-- The extra moment estimates are explicit. Neither enters the L theorem. -/
theorem GP_Y_BOUNDED_IFF (hQ : HigherPowerBound) (hG : CriticalMomentBound) :
    _root_.RiemannHypothesis ↔ BoundedYOften := by
  constructor
  · intro h
    obtain ⟨C,hC⟩ := hG h
    refine ⟨C, fun n => ⟨n, le_rfl, ?_⟩⟩
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (Qscaled_nonneg n)) (W_pos n).le).trans (hC n)
  · exact RH_of_bounded_Y hQ

end AHVR.PrimeReconstruction.GPExceedance
