import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Monomial
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Complex.Basic

/-! Evaluation of the polynomial coefficient transform on the real radius.
Each monomial gives a geometric series and an elementary Mellin integral. -/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

open MeasureTheory

private theorem mono_integral (n : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    (∫ t in (0 : ℝ)..1, t ^ n * t ^ (s-1)) = 1 / ((n : ℝ) + s) := by
  have hp : 0 ≤ (n : ℝ) + (s-1) := add_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hs)
  have he : (∫ t in (0 : ℝ)..1, t ^ n * t ^ (s-1)) =
      ∫ t in (0 : ℝ)..1, t ^ ((n : ℝ) + (s-1)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    change t ^ n * t ^ (s-1) = t ^ ((n : ℝ) + (s-1))
    simpa only [Real.rpow_natCast] using
      (Real.rpow_add_of_nonneg ht.1 (Nat.cast_nonneg n)
        (sub_nonneg.mpr hs)).symm
  have hlt : -1 < (n : ℝ) + (s-1) := by linarith
  have hn : (n : ℝ) + (s-1) + 1 ≠ 0 := by linarith
  rw [he, integral_rpow (Or.inl hlt), Real.one_rpow, Real.zero_rpow hn,
    sub_zero, show (n : ℝ) + (s-1) + 1 = (n : ℝ) + s by ring]

private theorem mono_mellin (n : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    HasSum (fun k => mono n k * r ^ k)
      ((1/(1-r)) * (∫ t in (0 : ℝ)..1, t ^ n * t ^ ((1/(1-r))-1))) := by
  have hd : 0 < 1-r := sub_pos.mpr hr'
  have hs : 1 ≤ 1/(1-r) := (le_div_iff₀ hd).mpr (by linarith)
  have hn : 0 < (n : ℝ) + 1 := by positivity
  let x : ℝ := ((n : ℝ) / (n+1)) * r
  have h0 : 0 ≤ x := mul_nonneg (div_nonneg (Nat.cast_nonneg n) hn.le) hr.le
  have hlt : x < 1 := by
    refine (mul_le_of_le_one_right (div_nonneg (Nat.cast_nonneg n) hn.le) hr'.le).trans_lt ?_
    rw [div_lt_iff₀ hn]
    linarith
  have he : (1-x) * ((n : ℝ) + 1) = (1-r) * ((n : ℝ) + 1/(1-r)) := by
    unfold x
    field_simp [hd.ne', hn.ne'] <;> ring
  have hv : (1/(1-r)) * (1 / ((n : ℝ) + 1/(1-r))) =
      (1-x)⁻¹ * ((n : ℝ) + 1)⁻¹ := by
    rw [div_mul_div_comm, one_mul, ← he, ← div_div, one_div, div_eq_mul_inv]
  rw [mono_integral n hs, hv]
  refine ((hasSum_geometric_of_lt_one h0 hlt).mul_right _).congr_fun fun k => ?_
  unfold mono x
  rw [mul_pow]
  ring

theorem poly_mellin_real (p : ℕ →₀ ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    HasSum (fun k => polySeq p k * r ^ k)
      ((1/(1-r)) * (∫ t in (0 : ℝ)..1, polyVal p t * t ^ ((1/(1-r))-1))) := by
  let s : ℝ := 1/(1-r)
  have hs : 0 ≤ s-1 :=
    sub_nonneg.mpr ((le_div_iff₀ (sub_pos.mpr hr')).mpr (by linarith))
  have hc (n : ℕ) : Continuous (fun t : ℝ => p n * (t ^ n * t ^ (s-1))) :=
    continuous_const.mul ((continuous_id.pow n).mul (Real.continuous_rpow_const hs))
  change HasSum (fun k => polySeq p k * r ^ k)
    (s * (∫ t in (0 : ℝ)..1, polyVal p t * t ^ (s-1)))
  simp only [polySeq, polyVal, Finset.sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum (s := p.support)
    (f := fun n (t : ℝ) => p n * (t ^ n * t ^ (s-1))) (μ := volume)
    (fun n _ => (hc n).intervalIntegrable 0 1), Finset.mul_sum]
  refine hasSum_sum (s := p.support)
    (f := fun n k => p n * (mono n k * r ^ k))
    (a := fun n => s * (∫ t in (0 : ℝ)..1, p n * (t ^ n * t ^ (s-1)))) ?_
  intro n _
  rw [intervalIntegral.integral_const_mul, mul_left_comm s (p n)]
  exact (mono_mellin n hr hr').mul_left (p n)

theorem poly_mellin (p : ℕ →₀ ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    (∑' n : ℕ, (polySeq p n : ℂ) * (r : ℂ) ^ n) =
      ↑((1/(1-r)) * (∫ t in (0 : ℝ)..1, polyVal p t * t ^ ((1/(1-r))-1))) := by
  have h := Complex.hasSum_ofReal.mpr (poly_mellin_real p hr hr')
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using h.tsum_eq

end PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

end
