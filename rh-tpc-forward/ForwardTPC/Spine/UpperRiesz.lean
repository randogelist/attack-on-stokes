import RHRed.DirectSum
import RHRed.Error
import RHRed.Wave
import RHRed.Mass

/-!
# Upper first Riesz sum from RH

The finite explicit formula enters with the opposite sign from the lower
estimate. Integrating each wave before taking its absolute value gains the
second denominator. The early interval costs at most a Chebyshev constant
times T², which fits the error budget at the chosen height.
-/

set_option autoImplicit false
noncomputable section

namespace RHRed
open MeasureTheory GRHReorg.SignedLandau
namespace Box
open Formalism.MainNotions.GlobalTheoryTheory

private theorem upper_centered (u : ℝ) :
    psi0 principal u = (classPsi 1 u : ℂ) - (u : ℂ) := by
  rw [psi0, if_pos (show principal = 1 from rfl), classPsi, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [if_pos (show j % 1 = 1 % 1 by omega),
    show (j : ZMod 1) = 1 from Subsingleton.elim _ _, map_one, mul_one]

private theorem excess_envelope :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 4 ≤ X → ∃ T : ℝ, ∃ hT : 2 ≤ T,
      T ≤ X ∧ T ^ 2 ≤ X * Real.sqrt X ∧ ∀ u : ℝ, T ≤ u → u ≤ X →
        classPsi 1 u - u ≤ C * Real.sqrt X -
          ∑ z ∈ (zeros_finite hT).toFinset, (wave z u).re := by
  classical
  obtain ⟨A, hA, hf⟩ := GlobalTheory.ExplicitFormula.truncated_explicit_formula
  let S : ℝ := ∑ᶠ z ∈ zeros 1, mult z / ‖z‖
  obtain ⟨C, hC, hbudget⟩ := error_budget A S hA.le
  refine ⟨C, hC, ?_⟩
  intro X hX
  obtain ⟨T, hT, hTX, hs, hb⟩ := hbudget X hX
  refine ⟨T, hT, hTX, hs, ?_⟩
  intro u hTu hu
  have h := (hf 1 principal primitive_one u T hT hTu).2
  have h' : ‖psi0 principal u + ∑ᶠ z ∈ zeros T, wave z u‖ ≤
      A * (u * Real.log (u*T) ^ 2 / T + Real.log u + S) := by
    simpa only [Nat.cast_one, one_mul, S, zeros, wave, mult, Complex.ofReal_natCast] using h
  rw [upper_centered, finsum_mem_eq_finite_toFinset_sum _ (zeros_finite hT)] at h'
  have hl := (Complex.re_le_norm _).trans (h'.trans (hb u hTu hu))
  rw [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re, Complex.re_sum] at hl
  linarith only [hl]

private theorem upper_endpoint_le {z : ℂ} (hz : 0 < z.re) {u X : ℝ}
    (hu : 0 < u) (huX : u ≤ X) (hcap : X ^ z.re ≤ 2 * Real.sqrt X) :
    ‖(u : ℂ) ^ (z + 1)‖ ≤ 2 * (X * Real.sqrt X) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.add_re, Complex.one_re]
  calc
    _ ≤ X ^ (z.re + 1) := Real.rpow_le_rpow hu.le huX (by linarith)
    _ = X ^ z.re * X := by rw [Real.rpow_add (hu.trans_le huX), Real.rpow_one]
    _ ≤ (2 * Real.sqrt X) * X := mul_le_mul_of_nonneg_right hcap (hu.le.trans huX)
    _ = _ := by ring

private theorem neg_integral_wave_le {z : ℂ} (hz : 0 < z.re) {T X : ℝ} (hT : 2 ≤ T) (hTX : T ≤ X)
    (hcap : X ^ z.re ≤ 2 * Real.sqrt X) :
    -(∫ u in T..X, (wave z u).re) ≤ 4 * (X * Real.sqrt X) * weight z := by
  have hT0 : 0 < T := by linarith
  have hX0 : 0 < X := hT0.trans_le hTX
  have hdiff : ‖(X : ℂ) ^ (z + 1) - (T : ℂ) ^ (z + 1)‖ ≤
      4 * (X * Real.sqrt X) := by
    refine (norm_sub_le _ _).trans ?_
    linarith only [upper_endpoint_le hz hX0 le_rfl hcap, upper_endpoint_le hz hT0 hTX hcap]
  have hint : IntervalIntegrable (wave z) MeasureTheory.volume T X := by
    have hc : Continuous (wave z) := by
      change Continuous (fun u : ℝ => (mult z : ℂ) * ((u : ℂ) ^ z / z))
      exact continuous_const.mul ((Complex.continuous_ofReal_cpow_const hz).div_const z)
    exact hc.intervalIntegrable T X
  have hre : (∫ u in T..X, (wave z u).re) = (∫ u in T..X, wave z u).re :=
    Complex.reCLM.intervalIntegral_comp_comm hint
  have hcalc : (∫ u in T..X, wave z u) =
      (mult z : ℂ) * ((((X : ℂ) ^ (z + 1) - (T : ℂ) ^ (z + 1)) / (z + 1)) / z) := by
    unfold wave
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      integral_cpow (r := z) (Or.inl (by linarith))]
  rw [hre, hcalc]
  refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
  rw [norm_mul, Complex.norm_of_nonneg (mult_nonneg z), norm_div, norm_div]
  calc
    _ ≤ mult z * ((4 * (X * Real.sqrt X) / ‖z + 1‖) / ‖z‖) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hdiff (norm_nonneg _)) (norm_nonneg _)) (mult_nonneg z)
    _ = _ := by
      simp only [weight, div_eq_mul_inv]
      ac_rfl

private theorem cap_of_rh (hrh : _root_.RiemannHypothesis) {T X : ℝ} {z : ℂ}
    (hz : z ∈ zeros T) : X ^ z.re ≤ 2 * Real.sqrt X := by
  obtain ⟨h0, h1, _, hzero⟩ := hz
  have hzeta : riemannZeta z = 0 := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hzero
  have hne : z ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at h1
    exact lt_irrefl _ h1
  have htriv : ¬ ∃ n : ℕ, z = -2 * (n + 1) := by
    rintro ⟨n, he⟩
    have hz' : z = ((-2 * ((n : ℝ) + 1) : ℝ) : ℂ) := by simpa using he
    rw [hz', Complex.ofReal_re] at h0
    linarith only [h0, Nat.cast_nonneg (α := ℝ) n]
  rw [hrh z hzeta htriv hne, ← Real.sqrt_eq_rpow]
  linarith only [Real.sqrt_nonneg X]

private theorem classPsi_eq_psi (u : ℝ) : classPsi 1 u = Chebyshev.psi u := by
  have hi : Finset.Ioc 0 ⌊u⌋₊ = Finset.Icc 1 ⌊u⌋₊ := by
    ext j
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [classPsi, Chebyshev.psi, hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [if_pos (show j % 1 = 1 % 1 by omega)]

private theorem psi_interval (a b : ℝ) :
    IntervalIntegrable (classPsi 1) volume a b :=
  (NativeClassEuler.classPsi_monotone 1).intervalIntegrable

private theorem initial_interval {T : ℝ} (hT : 2 ≤ T) :
    (∫ u in (1 : ℝ)..T, classPsi 1 u) ≤ (Real.log 4 + 4) * T ^ 2 := by
  have hT0 : 0 ≤ T := by linarith only [hT]
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hc : classPsi 1 T ≤ (Real.log 4 + 4) * T := by
    rw [classPsi_eq_psi]
    exact Chebyshev.psi_le_const_mul_self hT0
  calc
    _ ≤ ∫ _u in (1 : ℝ)..T, (Real.log 4 + 4) * T := by
      apply intervalIntegral.integral_mono_on (show (1 : ℝ) ≤ T by linarith only [hT])
        (psi_interval 1 T) intervalIntegrable_const
      exact fun _ hu => ((NativeClassEuler.classPsi_monotone 1) hu.2).trans hc
    _ = (T - 1) * ((Real.log 4 + 4) * T) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ T * ((Real.log 4 + 4) * T) :=
      mul_le_mul_of_nonneg_right (sub_le_self T zero_le_one) (by positivity)
    _ = _ := by ring

private theorem upper_box (hrh : _root_.RiemannHypothesis) :
    ∃ B : ℝ, 0 < B ∧ ∀ X : ℝ, 4 ≤ X →
      (∫ u in (1 : ℝ)..X, classPsi 1 u) ≤ X^2 / 2 + B * X * Real.sqrt X := by
  classical
  obtain ⟨M, hM, hm⟩ := bounded_mass
  obtain ⟨C, hC, hc⟩ := excess_envelope
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨(Real.log 4 + 4) + C + 4*M, by positivity, ?_⟩
  intro X hX
  have hx : 0 ≤ X := by linarith
  obtain ⟨T, hT, hTX, hs, hb⟩ := hc X hX
  let Z := (zeros_finite hT).toFinset
  let f (z : ℂ) (u : ℝ) := (wave z u).re
  have hz (z : ℂ) (h : z ∈ Z) : z ∈ zeros T := (zeros_finite hT).mem_toFinset.mp h
  have hi (z : ℂ) (h : z ∈ Z) : IntervalIntegrable (f z) volume T X :=
    wave_integrable (hz z h).1 T X
  have hiSum : IntervalIntegrable (fun u => ∑ z ∈ Z, f z u) volume T X := by
    simpa only [← Finset.sum_apply] using (IntervalIntegrable.sum Z (f := f) hi)
  have hid : IntervalIntegrable (fun u : ℝ => u) volume T X :=
    continuous_id.intervalIntegrable _ _
  have bound : (∫ u in T..X, classPsi 1 u - u) ≤
      ∫ u in T..X, C * Real.sqrt X - ∑ z ∈ Z, f z u := by
    apply intervalIntegral.integral_mono_on hTX ((psi_interval T X).sub hid)
      (intervalIntegrable_const.sub hiSum)
    exact fun u hu => hb u hu.1 hu.2
  rw [intervalIntegral.integral_sub (psi_interval T X) hid, integral_id,
    intervalIntegral.integral_sub intervalIntegrable_const hiSum,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_finsetSum
      (s := Z) (f := f) hi] at bound
  have hw : -(∑ z ∈ Z, ∫ u in T..X, f z u) ≤ 4 * (X * Real.sqrt X) * M := by
    rw [← Finset.sum_neg_distrib]
    calc
      _ ≤ ∑ z ∈ Z, 4 * (X * Real.sqrt X) * weight z :=
        Finset.sum_le_sum fun z h =>
          neg_integral_wave_le (hz z h).1 hT hTX (cap_of_rh hrh (hz z h))
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hm T hT) (by positivity)
  have ht := (initial_interval hT).trans
    (mul_le_mul_of_nonneg_left hs (show 0 ≤ Real.log 4 + 4 by positivity))
  have herr := mul_le_mul_of_nonneg_right (sub_le_self X (show 0 ≤ T by linarith))
    (show 0 ≤ C * Real.sqrt X by positivity)
  rw [← intervalIntegral.integral_add_adjacent_intervals (psi_interval 1 T) (psi_interval T X)]
  linarith only [bound, hw, ht, herr, sq_nonneg T]

end Box

theorem primeSum_upper_of_rh (hrh : _root_.RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 4 ≤ n →
      primeSum n ≤ (n : ℝ)^2 / 2 + K * (n : ℝ) * Real.sqrt n := by
  obtain ⟨K, hK, hb⟩ := Box.upper_box hrh
  refine ⟨K, hK, ?_⟩
  intro n hn
  rw [primeSum_integral n (by omega)]
  exact hb n (by exact_mod_cast hn)

end RHRed
end
