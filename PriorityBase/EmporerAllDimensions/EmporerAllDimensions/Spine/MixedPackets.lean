import EmporerAllDimensions.Spine.MixedParseval
import EmporerAllDimensions.Spine.MixedMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Complex.BigOperators

/-! The exact sinc packet and the order-zero case of (6). The cell frequency
parameter is real. Only the Fourier basis label is integral. -/

set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.MixedPackets

open MeasureTheory
open scoped BigOperators

variable {a b : ℕ}

def phase (z t : ℝ) : ℂ :=
  Complex.exp (((2 * (z * Real.pi) * t : ℝ) : ℂ) * Complex.I)

theorem sinc_eq (z : ℝ) : BX01.cardinalSinc z = Real.sinc (z * Real.pi) := by
  simp [BX01.cardinalSinc, Real.sinc, Real.pi_ne_zero]

theorem phase_integral (z : ℝ) :
    (∫ t in Set.Ico (-(1 / 2 : ℝ)) (1 / 2), phase z t) = (BX01.cardinalSinc z : ℂ) := by
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (show -(1 / 2 : ℝ) ≤ 1 / 2 by norm_num), sinc_eq]
  let r := z * Real.pi
  change (∫ t in -(1 / 2 : ℝ)..(1 / 2 : ℝ),
    Complex.exp (((2 * r * t : ℝ) : ℂ) * Complex.I)) = (Real.sinc r : ℂ)
  by_cases hr : r = 0
  · norm_num [hr, intervalIntegral.integral_const]
  have hn : 2 * r ≠ 0 := mul_ne_zero (by norm_num) hr
  rw [intervalIntegral.integral_comp_mul_left
    (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) hn,
    show 2 * r * (-(1 / 2 : ℝ)) = -r by ring,
    show 2 * r * (1 / 2 : ℝ) = r by ring, integral_exp_mul_I_eq_sinc]
  rw [Complex.real_smul]
  push_cast
  field_simp
  exact (div_eq_iff (Complex.ofReal_ne_zero.mpr hr)).mpr (mul_comm _ _)

def plane (y t : Residual b) : ℂ := ∏ j, phase (-(y j)) (t j)

theorem plane_norm (y t : Residual b) : ‖plane y t‖ = 1 := by
  simp only [plane, phase, norm_prod, Complex.norm_exp_ofReal_mul_I, Finset.prod_const_one]

theorem plane_memLp (y : Residual b) : MemLp (plane y) 2 (volume.restrict (cube b)) := by
  letI : IsProbabilityMeasure (volume.restrict (cube b)) :=
    ⟨by rw [Measure.restrict_apply_univ, MixedMeasure.cube_volume]⟩
  have hc : Continuous (plane y) := by unfold plane phase; fun_prop
  exact (memLp_const (1 : ℝ)).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => (plane_norm y t).le)

theorem plane_analysis (y : Residual b) (n : Lattice b) :
    BX01.cellAnalysis (plane y) n = (BX01.packet n y : ℂ) := by
  let f : Fin b → ℝ → ℂ := fun j => phase ((n j : ℝ) - y j)
  have he (t : Residual b) :
      plane y t * Complex.exp
        ((∑ j, (n j : ℂ) * (t j : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I)) =
      ∏ j, f j (t j) := by
    rw [plane, Finset.sum_mul, Complex.exp_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    unfold f phase
    rw [← Complex.exp_add]
    apply congrArg Complex.exp
    push_cast
    ring
  unfold BX01.cellAnalysis
  simp_rw [he]
  rw [MixedMeasure.cube_eq_pi]
  change (∫ t, ∏ j, f j (t j) ∂(Measure.pi (fun _ : Fin b => (volume : Measure ℝ))).restrict
    (Set.univ.pi (fun _ : Fin b => Set.Ico (-(1 / 2 : ℝ)) (1 / 2)))) = _
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod f, BX01.packet,
    Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro j _
  unfold f
  rw [phase_integral, sinc_eq, sinc_eq, ← neg_sub (y j) (n j : ℝ), neg_mul, Real.sinc_neg]

theorem packet_parseval (y : Residual b) :
    HasSum (fun n => ‖(BX01.packet n y : ℂ)‖ ^ 2) 1 := by
  have h := MixedParseval.cell_parseval (plane y) (plane_memLp y)
  simpa [plane_analysis, plane_norm, setIntegral_const, Measure.real,
    MixedMeasure.cube_volume] using h

/-- Each row at fixed k has norm one in the residual index, uniformly in x. -/
theorem wave_parseval (a b : ℕ) (k : Lattice (a + b)) (x : Residual (a + b)) :
    HasSum (fun n : Lattice b => ‖BX01.wave (a := a) (b := b) k n x‖ ^ 2) 1 := by
  have hphase : ‖BX03.character k x‖ = 1 := by
    rw [BX03.character_eq]
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply,
      Circle.norm_coe, Finset.prod_const_one]
  change HasSum (fun n : Lattice b =>
    ‖BX03.character k x * (BX01.packet n (fun j => x (Fin.natAdd a j)) : ℂ)‖ ^ 2) 1
  simpa only [norm_mul, hphase, one_mul] using
    (packet_parseval (b := b) (fun j => x (Fin.natAdd a j)))

end EmporerAllDimensions.MixedPackets
end
