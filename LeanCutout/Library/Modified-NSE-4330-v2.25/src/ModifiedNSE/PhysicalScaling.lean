import ModifiedNSE.Periodic
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Algebra.Order.Field.Pointwise

/-! Positive viscosity scaling of the physical periodic Navier–Stokes equation. -/

set_option autoImplicit false

namespace ModifiedNSE.Periodic
noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff Pointwise

variable {d : ℕ}

/-- Multiplication of the velocity datum by a real scalar. -/
def scaleField (s : ℝ) (a : Physical.Field d) : Physical.Field d :=
  fun x => s • a x

theorem scaleField_inv_scale {s : ℝ} (hs : s ≠ 0) (a : Physical.Field d) :
    scaleField s (scaleField s⁻¹ a) = a := by
  funext x
  simp [scaleField, smul_smul, hs]

private theorem coord_scale (s : ℝ) (f : Torus d → ℝ) (i : Fin d) (x : Torus d) :
    coordinateDerivative (fun y => s * f y) i x = s * coordinateDerivative f i x := by
  unfold coordinateDerivative
  exact deriv_const_mul_field s

private theorem div_scale (s : ℝ) (a : Physical.Field d) (x : Torus d) :
    divergence (scaleField s a) x = s * divergence a x := by
  simp only [divergence, scaleField, PiLp.smul_apply, smul_eq_mul, coord_scale, Finset.mul_sum]

theorem admissible_scale (s : ℝ) {a : Physical.Field d} (ha : Admissible a) :
    Admissible (scaleField s a) := by
  refine ⟨ha.1.const_smul s, ?_, ?_⟩
  · intro x
    rw [div_scale, ha.2.1 x, mul_zero]
  · change (∫ x, s • a x) = 0
    rw [integral_smul, ha.2.2, smul_zero]

private theorem time_scale (s : ℝ) (hs : 0 < s) (f : ℝ → ℝ) (t : ℝ) :
    derivWithin (fun r => s * f (s * r)) (Ici 0) t =
      s ^ 2 * derivWithin f (Ici 0) (s * t) := by
  rw [derivWithin_const_mul_field, derivWithin_comp_mul_left s f,
    LinearOrderedField.smul_Ici hs, mul_zero, smul_eq_mul]
  ring

private theorem convection_sum_scale (s : ℝ) (f g : Fin d → ℝ) :
    (∑ j, (s * f j) * (s * g j)) = s ^ 2 * ∑ j, f j * g j := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem equation_scale (s : ℝ) (hs : 0 < s) {ν t : ℝ}
    {u : Physical.Velocity d} {p : Pressure d} (h : EquationAt ν u p (s * t)) :
    EquationAt (s * ν) (fun r => scaleField s (u (s * r))) (fun r x => s ^ 2 * p (s * r) x) t := by
  intro x i
  simp only [scaleField, PiLp.smul_apply, smul_eq_mul, coord_scale]
  rw [time_scale s hs (fun r => u r x i) t]
  rw [convection_sum_scale s (fun j => u (s * t) x j)
    (fun j => coordinateDerivative (fun y => u (s * t) y i) j x)]
  rw [← Finset.mul_sum Finset.univ (fun j : Fin d =>
    coordinateDerivative (fun y => coordinateDerivative (fun z => u (s * t) z i) j y) j x) s]
  linear_combination s ^ 2 * h x i

/-- Rescale both time and velocity. Pressure scales quadratically. -/
theorem regular_scale {ν : ℝ} {a : Physical.Field d} (s : ℝ) (hs : 0 < s)
    (h : Regular ν a) : Regular (s * ν) (scaleField s a) := by
  obtain ⟨u, p, sol⟩ := h
  refine ⟨fun t => scaleField s (u (s * t)), fun t x => s ^ 2 * p (s * t) x, ?_⟩
  intro T hT
  have c := sol (s * T) (mul_pos hs hT)
  have htmem (t : ℝ) (ht : t ∈ Ico 0 T) : s * t ∈ Ico 0 (s * T) :=
    ⟨mul_nonneg hs.le ht.1, mul_lt_mul_of_pos_left ht.2 hs⟩
  let φ : ℝ × Space d → ℝ × Space d := fun z => (s * z.1, z.2)
  have hφ : ContDiff ℝ ∞ φ := by
    dsimp [φ]
    fun_prop
  have hm : MapsTo φ (Ico 0 T ×ˢ (univ : Set (Space d)))
      (Ico 0 (s * T) ×ˢ (univ : Set (Space d))) :=
    fun z hz => ⟨htmem z.1 hz.1, hz.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [mul_zero, c.initial]
  · exact (c.smooth_velocity.comp hφ.contDiffOn hm).const_smul s
  · exact (c.smooth_pressure.comp hφ.contDiffOn hm).const_smul (s ^ 2)
  · intro t ht
    exact equation_scale s hs (c.equation _ (htmem t ht))
  · intro t ht x
    rw [div_scale, c.solenoidal _ (htmem t ht) x, mul_zero]
  · intro t ht
    change (∫ x, s • u (s * t) x) = 0
    rw [integral_smul, c.mean_zero _ (htmem t ht), smul_zero]
  · intro t ht
    rw [integral_const_mul, c.pressure_mean_zero _ (htmem t ht), mul_zero]

/-- Unit-viscosity admission of the normalized datum is exactly admission of the original
datum at the positive target viscosity. -/
theorem regular_iff_unit_scale {ν : ℝ} (hν : 0 < ν) (a : Physical.Field d) :
    Regular ν a ↔ Regular 1 (scaleField ν⁻¹ a) := by
  constructor
  · intro h
    simpa only [inv_mul_cancel₀ hν.ne'] using regular_scale ν⁻¹ (inv_pos.mpr hν) h
  · intro h
    simpa only [mul_one, scaleField_inv_scale hν.ne'] using regular_scale ν hν h

end
end ModifiedNSE.Periodic
