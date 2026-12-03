import QFA.Endpoints.Energy.SquareBalance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Dissipation budgets from the change in the square of an absolutely
continuous energy envelope. -/

set_option autoImplicit false
set_option Elab.async true

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace QFA.Energy

/-- The absolutely continuous envelope associated with the dissipation profile.
The parameter `M` specializes to the initial spatial L2 norm. -/
def envelope (M ν : ℝ) (D : ℝ → ℝ) (t : ℝ) : ℝ :=
  M ^ 2 - 2 * ν * (∫ r in (0 : ℝ)..t, D r)

@[simp]
theorem envelope_zero (M ν : ℝ) (D : ℝ → ℝ) :
    envelope M ν D 0 = M ^ 2 := by
  simp [envelope]

theorem envelope_absolutelyContinuousOnInterval
    {M ν R : ℝ} {D : ℝ → ℝ}
    (hD : IntervalIntegrable D volume (0 : ℝ) R) :
    AbsolutelyContinuousOnInterval (envelope M ν D) 0 R := by
  have primitive := hD.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have constant : AbsolutelyContinuousOnInterval (fun _ : ℝ => M ^ 2) 0 R :=
    (show LipschitzOnWith 0 (fun _ : ℝ => M ^ 2) (uIcc 0 R) from
      fun _ _ _ _ => by simp).absolutelyContinuousOnInterval
  exact constant.sub (primitive.const_mul (2 * ν))

theorem envelope_hasDerivAt_ae
    {M ν R : ℝ} {D : ℝ → ℝ}
    (hD : IntervalIntegrable D volume (0 : ℝ) R) :
    ∀ᵐ t ∂volume, t ∈ uIcc (0 : ℝ) R →
      HasDerivAt (envelope M ν D) (-(2 * ν * D t)) t := by
  filter_upwards [hD.ae_hasDerivAt_integral] with t primitive ht
  exact ((primitive ht 0 (by simp)).const_mul (2 * ν)).const_sub (M ^ 2)

theorem envelope_product_intervalIntegrable
    {M ν R : ℝ} {D : ℝ → ℝ}
    (hD : IntervalIntegrable D volume (0 : ℝ) R) :
    IntervalIntegrable (fun t => envelope M ν D t * D t) volume 0 R := by
  exact hD.continuousOn_mul (envelope_absolutelyContinuousOnInterval hD).continuousOn

/-- The oriented square-work identity holds at every real scale, including zero.
It requires only absolute continuity and the stated almost-everywhere derivative. -/
theorem integral_decay_square {F D : ℝ → ℝ} {a b rate : ℝ}
    (ac : AbsolutelyContinuousOnInterval F a b)
    (decay : ∀ᵐ t ∂volume, t ∈ uIcc a b → HasDerivAt F (-(rate * D t)) t) :
    (∫ t in a..b, F t * D t) * (2 * rate) = (F a) ^ 2 - (F b) ^ 2 := by
  apply SquareBalance.integrated
  calc
    -(2 * rate) * (∫ t in a..b, F t * D t) =
        ∫ t in a..b, -(2 * rate) * (F t * D t) := (intervalIntegral.integral_const_mul ..).symm
    _ = ∫ t in a..b, deriv (fun s => F s * F s) t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [decay] with t ht htmem
      have at_t := ht (uIoc_subset_uIcc htmem)
      exact (SquareBalance.derivative rate (F t) (D t)).symm.trans (at_t.mul at_t).deriv.symm
    _ = F b * F b - F a * F a := (ac.fun_mul ac).integral_deriv_eq_sub

theorem envelope_product_integral
    {M ν R : ℝ} {D : ℝ → ℝ}
    (hν : ν ≠ 0)
    (hD : IntervalIntegrable D volume (0 : ℝ) R) :
    (∫ t in (0 : ℝ)..R, envelope M ν D t * D t) =
      (M ^ 4 - (envelope M ν D R) ^ 2) / (4 * ν) := by
  let F := envelope M ν D
  have balance := integral_decay_square (F := F) (D := D) (rate := 2 * ν)
    (envelope_absolutelyContinuousOnInterval hD) (envelope_hasDerivAt_ae hD)
  have four : (2 : ℝ) * (2 * ν) = 4 * ν := by
    rw [← mul_assoc, show (2 : ℝ) * 2 = 4 from (Nat.cast_mul (α := ℝ) 2 2).symm]
  rw [four, show F 0 = M ^ 2 from envelope_zero .., ← pow_mul] at balance
  exact (eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (by decide : 4 ≠ 0)) hν)).mpr balance

theorem product_budget_of_envelope_identity
    {E D F : ℝ → ℝ} {M ν R : ℝ}
    (hR : 0 ≤ R) (hν : 0 < ν)
    (hFD : IntervalIntegrable (fun t => F t * D t) volume (0 : ℝ) R)
    (hEm : AEStronglyMeasurable E (volume.restrict (Ioo (0 : ℝ) R)))
    (hDm : AEStronglyMeasurable D (volume.restrict (Ioo (0 : ℝ) R)))
    (hDnn : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) R), 0 ≤ D t)
    (hEnn : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) R), 0 ≤ E t)
    (hEF : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) R), E t ≤ F t)
    (hidentity : (∫ t in (0 : ℝ)..R, F t * D t) =
      (M ^ 4 - (F R) ^ 2) / (4 * ν)) :
    Integrable (fun t => E t * D t) (volume.restrict (Ioo (0 : ℝ) R)) ∧
      (∫ t in (0 : ℝ)..R, E t * D t) ≤
        (M ^ 4 - (F R) ^ 2) / (4 * ν) ∧
      (∫ t in (0 : ℝ)..R, E t * D t) ≤ M ^ 4 / (4 * ν) := by
  let μ := volume.restrict (Ioo (0 : ℝ) R)
  have integrableFD : Integrable (fun t => F t * D t) μ := by
    simpa only [μ, IntegrableOn, restrict_Ioo_eq_restrict_Ioc] using hFD.1
  have nonnegED := hEnn.and hDnn |>.mono (fun _ h => mul_nonneg h.1 h.2)
  have bounded := hEF.and hDnn |>.mono (fun _ h => mul_le_mul_of_nonneg_right h.1 h.2)
  have integrableED := integrableFD.mono_nonneg (hEm.mul hDm) nonnegED bounded
  have comparison := integral_mono_ae integrableED integrableFD bounded
  have residual : (∫ t in (0 : ℝ)..R, E t * D t) ≤ (M ^ 4 - (F R) ^ 2) / (4 * ν) := by
    rw [← hidentity, intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR]
    simpa only [μ, Pi.mul_apply, restrict_Ioo_eq_restrict_Ioc] using! comparison
  exact ⟨integrableED, residual, residual.trans
    (div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (mul_nonneg (Nat.cast_nonneg 4) hν.le))⟩

theorem product_budget
    {E D : ℝ → ℝ} {M ν R : ℝ}
    (hR : 0 ≤ R) (hν : 0 < ν)
    (hD : IntervalIntegrable D volume (0 : ℝ) R)
    (hEm : AEStronglyMeasurable E (volume.restrict (Ioo (0 : ℝ) R)))
    (hDnn : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) R), 0 ≤ D t)
    (hEnn : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) R), 0 ≤ E t)
    (hEF : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) R),
      E t ≤ envelope M ν D t) :
    Integrable (fun t => E t * D t) (volume.restrict (Ioo (0 : ℝ) R)) ∧
      (∫ t in (0 : ℝ)..R, E t * D t) ≤
        (M ^ 4 - (envelope M ν D R) ^ 2) / (4 * ν) ∧
      (∫ t in (0 : ℝ)..R, E t * D t) ≤ M ^ 4 / (4 * ν) := by
  have measurableD : AEStronglyMeasurable D (volume.restrict (Ioo (0 : ℝ) R)) := by
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact hD.aestronglyMeasurable
  exact product_budget_of_envelope_identity hR hν (envelope_product_intervalIntegrable hD)
    hEm measurableD hDnn hEnn hEF (envelope_product_integral hν.ne' hD)

theorem product_budget_Ioo
    {E D : ℝ → ℝ} {M ν R : ℝ}
    (hR : 0 ≤ R) (hν : 0 < ν)
    (hD : IntervalIntegrable D volume (0 : ℝ) R)
    (hEm : AEStronglyMeasurable E (volume.restrict (Ioo (0 : ℝ) R)))
    (hDnn : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) R), 0 ≤ D t)
    (hEnn : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) R), 0 ≤ E t)
    (hEF : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) R),
      E t ≤ envelope M ν D t) :
    Integrable (fun t => E t * D t) (volume.restrict (Ioo (0 : ℝ) R)) ∧
      (∫ t in Ioo (0 : ℝ) R, E t * D t) ≤ M ^ 4 / (4 * ν) := by
  obtain ⟨integrable, _, upper⟩ := product_budget hR hν hD hEm hDnn hEnn hEF
  exact ⟨integrable, by simpa only [intervalIntegral.integral_of_le hR,
    ← restrict_Ioo_eq_restrict_Ioc] using upper⟩

end QFA.Energy
