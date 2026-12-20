import PreLean.Foundations.A7HausdorffMoments
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

/-!
The continuous difference after y = x⁻² can be recovered from the tail
of the odd samples. The test y ↦ h(y) turns the last moment comparison
into an integral of a nonnegative square.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02Riesz

open MeasureTheory Secondgen.Foundations.A7 Set

private def clamp01 := Set.projIcc (0 : ℝ) 1 zero_le_one

private theorem clamp_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    clamp01 x = ⟨x, hx⟩ := Set.projIcc_of_mem zero_le_one hx

private theorem test_integrable {h : ℝ → ℝ} (hc : ContinuousOn h (Icc 0 1))
    (f : TestSpace) : IntegrableOn (fun x => (h x : ℂ) * f (clamp01 x)) (Icc 0 1) := by
  have he : Continuous (fun x => f (clamp01 x)) := f.continuous.comp continuous_projIcc
  exact ((Complex.continuous_ofReal.comp_continuousOn hc).mul he.continuousOn).integrableOn_Icc

private def momentMap (h : ℝ → ℝ) (hc : ContinuousOn h (Icc 0 1)) :
    TestSpace →ₗ[ℂ] ℂ where
  toFun := fun f => ∫ x in Icc (0:ℝ) 1, (h x : ℂ) * f (clamp01 x)
  map_add' f g := by
    simp only [ContinuousMap.add_apply, mul_add]
    exact integral_add (test_integrable hc f) (test_integrable hc g)
  map_smul' c f := by
    simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_left_comm _ _ _)

private def momentFunctional (h : ℝ → ℝ) (hc : ContinuousOn h (Icc 0 1)) :
    TestFunctional :=
  (momentMap h hc).mkContinuous (∫ x in Icc (0:ℝ) 1, ‖h x‖) (by
    intro f
    change ‖∫ x in Icc (0:ℝ) 1, (h x : ℂ) * f (clamp01 x)‖ ≤ _
    rw [← integral_mul_const]
    have hh : Integrable (fun x => ‖h x‖) (volume.restrict (Icc (0:ℝ) 1)) :=
      hc.norm.integrableOn_Icc
    apply norm_integral_le_of_norm_le (hh.mul_const ‖f‖)
    refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (clamp01 x)) (norm_nonneg _))

/-- The project A7 density theorem identifies every continuous test.
Full support on the interval upgrades the resulting a.e. identity. -/
theorem continuous_zero_of_moments {h : ℝ → ℝ} (hc : ContinuousOn h (Icc 0 1))
    (mom : ∀ j : ℕ, (∫ y in Icc (0:ℝ) 1, h y * y^j) = 0) :
    ∀ x ∈ Icc (0:ℝ) 1, h x = 0 := by
  have hm : VanishesOnMonomials (momentFunctional h hc) := by
    intro j
    change (∫ y in Icc (0:ℝ) 1, (h y : ℂ) * monomial j (clamp01 y)) = 0
    calc
      _ = ∫ y in Icc (0:ℝ) 1, ((h y * y^j : ℝ) : ℂ) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro y hy
        change (h y : ℂ) * monomial j (clamp01 y) = ((h y * y^j : ℝ) : ℂ)
        rw [clamp_mem hy, Complex.ofReal_mul, Complex.ofReal_pow] <;> rfl
      _ = 0 := by rw [integral_complex_ofReal, mom, Complex.ofReal_zero]
  let t : TestSpace := ⟨fun y => (h y : ℂ),
    Complex.continuous_ofReal.comp hc.domRestrict⟩
  have ht := hausdorff_unique (momentFunctional h hc) hm t
  change (∫ y in Icc (0:ℝ) 1, (h y : ℂ) * t (clamp01 y)) = 0 at ht
  have hs : (∫ y in Icc (0:ℝ) 1, h y * h y) = 0 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, Complex.ofReal_zero, ← ht]
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    change ((h y * h y : ℝ) : ℂ) = (h y : ℂ) * t (clamp01 y)
    rw [clamp_mem hy, Complex.ofReal_mul] <;> rfl
  have hu : ContinuousOn (fun y => h y * h y) (Icc 0 1) := hc.mul hc
  have hae := (integral_eq_zero_iff_of_nonneg (fun y => mul_self_nonneg (h y))
    hu.integrableOn_Icc).mp hs
  intro x hx
  have he : h x * h x = 0 :=
    Measure.eqOn_Icc_of_ae_eq (μ := (volume : Measure ℝ)) (g := fun _ : ℝ => (0 : ℝ))
      zero_ne_one hae hu continuousOn_const hx
  exact mul_self_eq_zero.mp he

end Secondgen.Admission.OddURH.O02Riesz

end
