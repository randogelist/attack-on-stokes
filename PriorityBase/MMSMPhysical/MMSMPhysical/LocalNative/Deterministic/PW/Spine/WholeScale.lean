import MMSMPhysical.LocalNative.Deterministic.main

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Set Filter FourierTransform
open scoped ENNReal Interval ContDiff Topology InnerProductSpace FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic.PW
variable {d : ℕ} {ν H R : ℝ} {a : Euclidean.Datum d}
  {u : Euclidean.Velocity d} {p : Euclidean.Pressure d}
local notation "X" => Euclidean.Space d

/-- All input conditions on a single snapshot. No time derivatives occur. -/
structure RegularSlice (v : Euclidean.Field d) : Prop where
  smooth : ContDiff ℝ ∞ v
  div : ∀ x, Euclidean.divergence v x = 0
  finite : Euclidean.FiniteSlice v
  moments : ∀ m, Euclidean.fieldMoment m v < ⊤

theorem regularSlice (hH : 0 < H)
    (sol : Euclidean.Evolution ν a u p (ENNReal.ofReal H))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) H) : RegularSlice (u t) := by
  have ha := active_of_time hH ht
  refine ⟨smooth_velocity hH sol ht, sol.solenoidal t ha, sol.finite_slices t ha, ?_⟩
  intro m
  obtain ⟨R, htR, hRH⟩ := exists_between ht.2
  obtain ⟨C, hC, hb⟩ := sol.sobolev_windows m R (ht.1.trans_lt htR).le
    ((ENNReal.ofReal_lt_ofReal_iff hH).mpr hRH)
  exact (hb t ⟨ht.1,htR.le⟩).trans_lt hC

theorem angular_raw_meas {v : Euclidean.Field d} (h : Euclidean.FiniteSlice v) :
    Measurable (AngularMoment.raw v h) := by
  change Measurable ((WithLp.toLp 2) ∘ Euclidean.angularFourier v h)
  apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).measurable.comp
  apply measurable_pi_lambda
  intro i
  exact (Lp.stronglyMeasurable
    ((Lp.fourierTransformₗᵢ X ℂ) ((h i).toLp (Euclidean.vectorComponent v i)))).measurable.comp
      (continuous_id.const_smul ((2 * Real.pi)⁻¹)).measurable

/-- Equation (5), directly for the angular representative, before choosing a lift. -/
theorem besselMoment_le (v : Euclidean.Field d) (h : Euclidean.FiniteSlice v) (m : ℕ) :
    (∫⁻ k, ENNReal.ofReal ((1 + ‖k‖ ^ 2) ^ m * ‖AngularMoment.raw v h k‖ ^ 2)
      ∂(angular d).μ) ≤
    ENNReal.ofReal (2 ^ m) * (Euclidean.fieldMoment 0 v + Euclidean.fieldMoment (2*m) v) := by
  rw [AngularMoment.formula v h 0, AngularMoment.formula v h (2*m)]
  let f (k : X) := ‖AngularMoment.raw v h k‖ ^ 2
  have hm : Measurable f := (angular_raw_meas h).norm.pow_const 2
  have hm₀ : Measurable (fun k : X => ENNReal.ofReal (‖k‖ ^ (0 : ℕ) * f k)) :=
    ((measurable_id.norm.pow_const 0).mul hm).ennreal_ofReal
  rw [← lintegral_add_left hm₀,
    ← lintegral_const_mul' (ENNReal.ofReal (2 ^ m)) _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro k
  change ENNReal.ofReal ((1 + ‖k‖ ^ 2) ^ m * f k) ≤
    ENNReal.ofReal (2 ^ m) * (ENNReal.ofReal (‖k‖ ^ (0 : ℕ) * f k) +
      ENNReal.ofReal (‖k‖ ^ (2*m) * f k))
  have hf : 0 ≤ f k := sq_nonneg _
  have hfm : 0 ≤ ‖k‖ ^ (2*m) * f k := mul_nonneg (by positivity) hf
  rw [pow_zero, one_mul, ← ENNReal.ofReal_add hf hfm,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ m),
    show f k + ‖k‖ ^ (2*m) * f k = (1 + ‖k‖ ^ (2*m)) * f k by ring, ← mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ hf
  rw [pow_mul]
  rcases le_total (‖k‖ ^ 2) 1 with h₁ | h₁
  · have hl := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖k‖ ^ 2)
      (by linarith : 1 + ‖k‖ ^ 2 ≤ 2) m
    exact hl.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  · have hl := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖k‖ ^ 2)
      (by linarith : 1 + ‖k‖ ^ 2 ≤ 2 * ‖k‖ ^ 2) m
    rw [mul_pow] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))

def snapshotPressure (v : Euclidean.Field d) : X → ℝ :=
  fun x => (𝓕⁻ (pressureModes v) x).re

def snapshotForce (ν : ℝ) (v : Euclidean.Field d) : Euclidean.Field d :=
  fun x => ν • Euclidean.laplacian v x - advect v x - Euclidean.gradient (snapshotPressure v) x


end MMSMPhysical.LocalNative.Deterministic.PW
end
