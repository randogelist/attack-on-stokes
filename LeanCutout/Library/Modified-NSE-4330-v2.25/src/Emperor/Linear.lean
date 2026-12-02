import Emperor.FourierEquiv
import SingularClosure.SmoothFourierLaplacian

/-! The arithmetic transform is real linear on the physical space of smooth solenoidal data. -/

set_option autoImplicit false

open MeasureTheory SingularClosure
open scoped BigOperators ContDiff

namespace Emperor

noncomputable section

theorem smoothSigmaZero_add {a b : Field} (ha : SmoothSigmaZero a)
    (hb : SmoothSigmaZero b) : SmoothSigmaZero (a + b) := by
  refine ⟨ha.smooth.add hb.smooth, ?_, ?_, ?_⟩
  · intro x i
    change a (x + unitVector i) + b (x + unitVector i) = a x + b x
    rw [ha.periodic x i, hb.periodic x i]
  · intro x
    calc
      divergence (a + b) x = divergence a x + divergence b x := by
        simp only [divergence, coordinateDerivative,
          fderiv_add (ha.smooth.differentiable (by simp) x)
            (hb.smooth.differentiable (by simp) x),
          ContinuousLinearMap.add_apply, PiLp.add_apply, Finset.sum_add_distrib]
      _ = 0 := by rw [ha.divergence_free x, hb.divergence_free x, add_zero]
  · refine ⟨ha.mean_zero.1.add hb.mean_zero.1, ?_⟩
    calc
      spatialMean (a + b) = spatialMean a + spatialMean b :=
        integral_add ha.mean_zero.1 hb.mean_zero.1
      _ = 0 := by rw [ha.mean_zero.2, hb.mean_zero.2, add_zero]

theorem smoothSigmaZero_real_smul (r : ℝ) {a : Field} (ha : SmoothSigmaZero a) :
    SmoothSigmaZero (r • a) := by
  refine ⟨ha.smooth.const_smul r, ?_, ?_, ?_⟩
  · intro x i
    change r • a (x + unitVector i) = r • a x
    rw [ha.periodic x i]
  · intro x
    calc
      divergence (r • a) x = r * divergence a x := by
        simp only [divergence, coordinateDerivative,
          fderiv_const_smul (ha.smooth.differentiable (by simp) x) r,
          ContinuousLinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      _ = 0 := by rw [ha.divergence_free x, mul_zero]
  · refine ⟨ha.mean_zero.1.smul r, ?_⟩
    calc
      spatialMean (r • a) = r • spatialMean a := integral_smul r a
      _ = 0 := by rw [ha.mean_zero.2, smul_zero]

/-- The subspace operations are the usual pointwise operations on velocity fields. -/
def smoothFieldSubmodule : Submodule ℝ Field where
  carrier := {a | SmoothSigmaZero a}
  zero_mem' := smoothSigmaZero_zero
  add_mem' := smoothSigmaZero_add
  smul_mem' := smoothSigmaZero_real_smul

/-- Actual cube Fourier integration followed by the arithmetic change of index. -/
def arithmeticFourier (a : Field) : ArithmeticCoeff := toArithmetic (datumFourierCoeff a)

theorem arithmeticFourier_add (a b : Field) (ha : Continuous a) (hb : Continuous b) :
    arithmeticFourier (a + b) = arithmeticFourier a + arithmeticFourier b := by
  unfold arithmeticFourier
  exact congrArg toArithmetic (datumFourierCoeff_add a b ha hb)

theorem arithmeticFourier_real_smul (r : ℝ) (a : Field) :
    arithmeticFourier (r • a) = r • arithmeticFourier a := by
  unfold arithmeticFourier
  exact congrArg toArithmetic (datumFourierCoeff_real_smul r a)

/-- A real-linear map on the concrete physical space. Coercing the input to a field
and evaluating at a prime index gives its actual Fourier coefficient. -/
def arithmeticFourierLinear : smoothFieldSubmodule →ₗ[ℝ] ArithmeticCoeff where
  toFun a := arithmeticFourier a.val
  map_add' a b := arithmeticFourier_add a.val b.val
    (show SmoothSigmaZero a.val from a.property).smooth.continuous
    (show SmoothSigmaZero b.val from b.property).smooth.continuous
  map_smul' r a := arithmeticFourier_real_smul r a.val

@[simp] theorem arithmeticFourierLinear_apply (a : smoothFieldSubmodule)
    (g : PrimeIndex) (i : Fin 3) :
    arithmeticFourierLinear a g i = datumFourierCoeff a.val (valuation g) i := rfl

theorem arithmeticFourierLinear_injective : Function.Injective arithmeticFourierLinear := by
  intro a b h
  apply smoothField_ext
  change toArithmetic (datumFourierCoeff a.val) = toArithmetic (datumFourierCoeff b.val) at h
  simpa only [toFourier_toArithmetic] using congrArg toFourier h

def arithmeticFourierLinearEquiv : smoothFieldSubmodule ≃ₗ[ℝ] arithmeticFourierLinear.range :=
  LinearEquiv.ofInjective arithmeticFourierLinear arithmeticFourierLinear_injective

/-- The range of the linear equivalence is specified by coefficient conditions alone. -/
theorem mem_arithmeticFourierLinear_range_iff (b : ArithmeticCoeff) :
    b ∈ arithmeticFourierLinear.range ↔
      AllWeightedMoments (toFourier b) ∧ SpectralReality (toFourier b) ∧
      SpectralMeanZero (toFourier b) ∧ SpectralSolenoidal (toFourier b) := by
  rw [constraints_iff_exists_smoothField]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨⟨a.val, a.property⟩, ?_⟩
    exact (toFourier_toArithmetic (datumFourierCoeff a.val)).symm
  · rintro ⟨a, ha⟩
    refine ⟨⟨a.val, a.property⟩, ?_⟩
    change toArithmetic (datumFourierCoeff a.val) = b
    rw [ha, toArithmetic_toFourier]

end

end Emperor
