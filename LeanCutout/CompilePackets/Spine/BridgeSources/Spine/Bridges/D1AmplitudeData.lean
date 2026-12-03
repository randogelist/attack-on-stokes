import ModifiedNSE.AllDimensions
import ModifiedNSE.PhysicalScaling

/-! Scalar amplitude preserves the native solenoidal data on both domains. -/

namespace AttackOnStokes.Bridges.D1_TRANSFER

open ModifiedNSE ModifiedNSE.AllDimensions

variable {d : ℕ}

private theorem whole_divergence_smul (v : Euclidean.Field d) (r : ℝ)
    (x : Euclidean.Space d) :
    Euclidean.divergence (r • v) x = r * Euclidean.divergence v x := by
  simp only [Euclidean.divergence, Euclidean.spatialDerivative, fderiv_const_smul_field,
    Pi.smul_apply, smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- The Euclidean amplitude line consists of divergence-free Schwartz data. -/
noncomputable def wholeAmplitude (a : Euclidean.Datum d) (x : ℝ) : Euclidean.Datum d where
  value := x • a.value
  divergence_free y := by
    change Euclidean.divergence (x • (a.value : Euclidean.Field d)) y = 0
    rw [whole_divergence_smul, a.divergence_free y, mul_zero]

/-- The periodic amplitude line consists of smooth, mean-zero, solenoidal data. -/
noncomputable def torusAmplitude (a : PeriodicDatum d) (x : ℝ) : PeriodicDatum d :=
  ⟨Periodic.scaleField x a.val, Periodic.admissible_scale x a.property⟩

theorem wholeAmplitude_value (a : Euclidean.Datum d) (x : ℝ) :
    (wholeAmplitude a x).value = x • a.value := rfl

theorem torusAmplitude_value (a : PeriodicDatum d) (x : ℝ) :
    (torusAmplitude a x).val = x • a.val := rfl

@[simp] theorem wholeAmplitude_zero_value (a : Euclidean.Datum d) :
    (wholeAmplitude a 0).value = 0 := by simp [wholeAmplitude_value]

@[simp] theorem torusAmplitude_zero_value (a : PeriodicDatum d) :
    (torusAmplitude a 0).val = 0 := by simp [torusAmplitude_value]

@[simp] theorem wholeAmplitude_one (a : Euclidean.Datum d) : wholeAmplitude a 1 = a := by
  cases a with
  | mk v h => simp [wholeAmplitude]

@[simp] theorem torusAmplitude_one (a : PeriodicDatum d) : torusAmplitude a 1 = a := by
  apply Subtype.ext
  simp [torusAmplitude_value]

end AttackOnStokes.Bridges.D1_TRANSFER
