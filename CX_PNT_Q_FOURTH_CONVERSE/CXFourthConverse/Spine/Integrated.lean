import RHRed.DirectSum
import RHRed.Explicit
import RHRed.Mass
import RHRed.Wave

/-!
The ordinary RH input supplies the height bound directly.  The integration
argument is adapted from rh-red/RHRed/Provider.lean.  This module uses
neither RHRed.LocalCap nor RHRed.Provider.
-/

set_option autoImplicit false

namespace RHRed.FourthConverse

open Box MeasureTheory GRHReorg.SignedLandau

theorem zero_re_of_rh (hrh : _root_.RiemannHypothesis) {T : ℝ} {z : ℂ}
    (hz : z ∈ Box.zeros T) : z.re = 1 / 2 := by
  obtain ⟨h0, h1, _, hzero⟩ := hz
  have hzeta : riemannZeta z = 0 := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hzero
  have hne : z ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at h1
    exact (lt_irrefl _ h1)
  have htriv : ¬∃ n : ℕ, z = -2 * (n + 1) := by
    rintro ⟨n, he⟩
    have hc : z = (((-2 : ℝ) * ((n : ℝ) + 1) : ℝ) : ℂ) := by
      push_cast
      exact he
    rw [hc, Complex.ofReal_re] at h0
    linarith only [h0, Nat.cast_nonneg (α := ℝ) n]
  exact hrh z hzeta htriv hne

private theorem cap_of_rh (hrh : _root_.RiemannHypothesis) {T X : ℝ} {z : ℂ}
    (hz : z ∈ Box.zeros T) : X ^ z.re ≤ 2 * Real.sqrt X := by
  rw [zero_re_of_rh hrh hz, ← Real.sqrt_eq_rpow]
  linarith only [Real.sqrt_nonneg X]

private theorem psi_integrable (a b : ℝ) :
    IntervalIntegrable (classPsi 1) volume a b :=
  (NativeClassEuler.classPsi_monotone 1).intervalIntegrable

/-- All heights use the same summable mass bound. -/
theorem integrated_box_of_rh (hrh : _root_.RiemannHypothesis) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ X : ℝ, 4 ≤ X →
      X^2 / 2 - B * (X * Real.sqrt X) ≤ ∫ u in (1 : ℝ)..X, classPsi 1 u := by
  classical
  obtain ⟨M, hM, hm⟩ := bounded_mass
  obtain ⟨C, hC, hc⟩ := deficit_envelope
  refine ⟨1 + C + 4*M, by linarith, ?_⟩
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
  have bound : (∫ u in T..X, u - classPsi 1 u) ≤
      ∫ u in T..X, C * Real.sqrt X + ∑ z ∈ Z, f z u := by
    apply intervalIntegral.integral_mono_on hTX (hid.sub (psi_integrable T X))
      (intervalIntegrable_const.add hiSum)
    exact fun u hu => hb u hu.1 hu.2
  rw [intervalIntegral.integral_sub hid (psi_integrable T X), integral_id,
    intervalIntegral.integral_add intervalIntegrable_const hiSum,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_finsetSum
      (s := Z) (f := f) hi] at bound
  have hw : (∑ z ∈ Z, ∫ u in T..X, f z u) ≤ 4 * (X * Real.sqrt X) * M := by
    calc
      _ ≤ ∑ z ∈ Z, 4 * (X * Real.sqrt X) * weight z :=
        Finset.sum_le_sum fun z h =>
          integral_wave_le (hz z h).1 hT hTX (cap_of_rh hrh (hz z h))
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hm T hT) (by positivity)
  have ht : 0 ≤ ∫ u in (1 : ℝ)..T, classPsi 1 u :=
    intervalIntegral.integral_nonneg (by linarith) (fun u _ => NativeClassEuler.classPsi_nonneg 1 u)
  have herr := mul_le_mul_of_nonneg_right (sub_le_self X (show 0 ≤ T by linarith))
    (show 0 ≤ C * Real.sqrt X by positivity)
  rw [← intervalIntegral.integral_add_adjacent_intervals (psi_integrable 1 T) (psi_integrable T X)]
  linarith only [bound, hw, ht, herr, hs, mul_nonneg hx (Real.sqrt_nonneg X)]

/-- The main term and error are both unnormalized. -/
def RootLower (F : ℕ → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
    (N : ℝ)^2 / 2 - K * ((N : ℝ) * Real.sqrt N) ≤ F N

/-- All positive integer cutoffs, including the three before the integral bound. -/
theorem psi_lower_of_rh (hrh : _root_.RiemannHypothesis) :
    RootLower RHRed.primeSum := by
  obtain ⟨B, hB, h⟩ := integrated_box_of_rh hrh
  refine ⟨B + 2, by linarith, ?_⟩
  intro N hN
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hnonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hs : 0 ≤ (N : ℝ) * Real.sqrt N := by positivity
  rw [RHRed.primeSum_integral N hN]
  by_cases h4 : 4 ≤ (N : ℝ)
  · linarith only [h _ h4, hs]
  have hi : 0 ≤ ∫ u in (1 : ℝ)..(N : ℝ), classPsi 1 u :=
    intervalIntegral.integral_nonneg hx (fun u _ => NativeClassEuler.classPsi_nonneg 1 u)
  have hroot : 1 ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hx
  have hfit : (N : ℝ)^2 / 2 ≤ 2 * ((N : ℝ) * Real.sqrt N) := by
    linarith only [mul_le_mul_of_nonneg_left
      (show (N : ℝ) ≤ 4 * Real.sqrt N by linarith) hnonneg]
  linarith only [hi, hfit, mul_nonneg (zero_le_one.trans hB) hs]

end RHRed.FourthConverse
