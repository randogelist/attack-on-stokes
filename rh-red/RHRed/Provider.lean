import RHRed.DirectSum
import RHRed.LocalCap
import RHRed.Explicit
import RHRed.Mass
import RHRed.Wave

/-!
A provider of PrimeSquareLower from the compact arithmetic estimate.
Integrating the truncated formula first gains the extra zero denominator.
The proof does not invoke an existing closed RH theorem.
-/

namespace RHRed
open MeasureTheory GRHReorg.SignedLandau
namespace Box

private theorem psi_int (a b : ℝ) :
    IntervalIntegrable (classPsi 1) volume a b :=
  (NativeClassEuler.classPsi_monotone 1).intervalIntegrable

/-- All heights use the same summable mass bound. -/
theorem integrated_box :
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
    apply intervalIntegral.integral_mono_on hTX (hid.sub (psi_int T X))
      (intervalIntegrable_const.add hiSum)
    exact fun u hu => hb u hu.1 hu.2
  rw [intervalIntegral.integral_sub hid (psi_int T X), integral_id,
    intervalIntegral.integral_add intervalIntegrable_const hiSum,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_finsetSum
      (s := Z) (f := f) hi] at bound
  have hw : (∑ z ∈ Z, ∫ u in T..X, f z u) ≤ 4 * (X * Real.sqrt X) * M := by
    calc
      _ ≤ ∑ z ∈ Z, 4 * (X * Real.sqrt X) * weight z :=
        Finset.sum_le_sum fun z h =>
          integral_wave_le (hz z h).1 hT hTX (cap hX (hz z h))
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hm T hT) (by positivity)
  have ht : 0 ≤ ∫ u in (1 : ℝ)..T, classPsi 1 u :=
    intervalIntegral.integral_nonneg (by linarith) (fun u _ => NativeClassEuler.classPsi_nonneg 1 u)
  have herr := mul_le_mul_of_nonneg_right (sub_le_self X (show 0 ≤ T by linarith))
    (show 0 ≤ C * Real.sqrt X by positivity)
  rw [← intervalIntegral.integral_add_adjacent_intervals (psi_int 1 T) (psi_int T X)]
  linarith only [bound, hw, ht, herr, hs, mul_nonneg hx (Real.sqrt_nonneg X)]

end Box

/-- Unconditional supply of the exact square bound, including n = 1. -/
theorem primeSquareLower : PrimeSquareLower := by
  obtain ⟨B, hB, h⟩ := Box.integrated_box
  refine ⟨B, by linarith, ?_⟩
  intro n hn
  by_cases hn1 : n = 1
  · subst n
    have hpos : 0 ≤ primeSum (1^2) := by
      rw [primeSum_integral _ (by norm_num)]
      simp
    rw [Nat.cast_one, one_pow, one_pow, mul_one]
    exact (sub_nonpos.mpr ((by norm_num : (1 : ℝ) / 2 ≤ 1).trans hB)).trans hpos
  have hn2 : 4 ≤ n^2 := by
    have h2 : 2 ≤ n := by omega
    exact Nat.pow_le_pow_left h2 2
  have hx : (4 : ℝ) ≤ ((n^2 : ℕ) : ℝ) := by exact_mod_cast hn2
  have hs := h _ hx
  rw [primeSum_integral _ (by omega : 1 ≤ n^2)]
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg n)] at hs
  rw [Nat.cast_pow]
  convert hs using 1 <;> ring

/-- The arithmetic provider and the modulus-one analytic implication. -/
theorem viaPrimeSquares : _root_.RiemannHypothesis :=
  fromPrimeSquaresDirect primeSquareLower

#print axioms primeSquareLower
#print axioms viaPrimeSquares
end RHRed
