import PriorityBase.ExpandingWindow

/-! Exact critical Serrin-action scaling on the interiors of Euclidean boxes. -/
namespace PriorityBase.BoxActionScaling

open ModifiedNSE MeasureTheory Set Metric
open scoped ENNReal NNReal Topology
noncomputable section

private theorem scale_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {L : ℝ} (hL : 0 < L) (s : Set E) (f : E → ℝ≥0∞) :
    (∫⁻ x in (fun y : E => L⁻¹ • y) ⁻¹' s, f (L⁻¹ • x) ∂μ) =
      ENNReal.ofReal (L ^ Module.finrank ℝ E) * ∫⁻ x in s, f x ∂μ := by
  let e : E ≃ᵐ E := (Homeomorph.smul (Units.mk0 L⁻¹ (inv_ne_zero hL.ne'))).toMeasurableEquiv
  calc
    _ = ∫⁻ x in s, f x ∂(μ.map e) := by
      rw [e.restrict_map, lintegral_map_equiv]
      rfl
    _ = _ := by
      change (∫⁻ x in s, f x ∂(μ.map (fun x : E => L⁻¹ • x))) = _
      rw [Measure.map_addHaar_smul μ (inv_ne_zero hL.ne'), inv_pow, inv_inv,
        abs_of_nonneg (pow_nonneg hL.le _), setLIntegral_smul_measure]
      rfl

/-- Fourth power of the spatial L²ᵈ seminorm restricted to the closed observation ball. -/
def density {d : ℕ} (R : ℝ) (u : Euclidean.Field d) : ℝ≥0∞ :=
  Euclidean.serrinDensity ((closedBall 0 R).indicator u)

private theorem density_formula {d : ℕ} (hd : 0 < d) (R : ℝ) (u : Euclidean.Field d) :
    density R u = (∫⁻ x in closedBall 0 R, ‖u x‖ₑ ^ (2*d)) ^ (2/(d:ℝ)) := by
  change eLpNorm ((closedBall 0 R).indicator u) ((2*d : ℕ) : ℝ≥0∞) volume ^ 4 = _
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by exact_mod_cast (show 2*d ≠ 0 by omega))
      (ENNReal.natCast_ne_top _), ENNReal.toReal_natCast]
  simp_rw [ENNReal.rpow_natCast]
  rw [← ENNReal.rpow_mul_natCast]
  congr 1
  push_cast
  ring

private theorem ball_preimage {d : ℕ} {L : ℝ} (hL : 0 < L) (R : ℝ) :
    (fun y : Euclidean.Space d => L⁻¹ • y) ⁻¹' closedBall 0 (R/L) = closedBall 0 R := by
  ext x
  simp only [mem_preimage, mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
  rw [← div_eq_inv_mul, div_le_div_iff_of_pos_right hL]


/-- The spatial fourth power acquires exactly the inverse time factor L⁻². -/
theorem density_scaled {d : ℕ} (hd : 0 < d) {L : ℝ} (hL : 0 < L)
    (R : ℝ) (u : Euclidean.Field d) :
    density R (fun x => L⁻¹ • u (L⁻¹ • x)) =
      ENNReal.ofReal ((L^2)⁻¹) * density (R/L) u := by
  let I := ∫⁻ x in closedBall 0 (R/L), ‖u x‖ₑ ^ (2*d)
  have change_space := scale_integral (volume : Measure (Euclidean.Space d)) hL
    (closedBall 0 (R/L)) (fun x => ‖u x‖ₑ ^ (2*d))
  rw [ball_preimage hL] at change_space
  simp only [finrank_euclideanSpace_fin] at change_space
  have invL : 0 < L⁻¹ := inv_pos.mpr hL
  have norm_scale (x : Euclidean.Space d) : ‖L⁻¹ • u (L⁻¹ • x)‖ₑ =
      ENNReal.ofReal L⁻¹ * ‖u (L⁻¹ • x)‖ₑ := by
    rw [← ofReal_norm, norm_smul, Real.norm_eq_abs, abs_of_pos invL,
      ENNReal.ofReal_mul invL.le, ofReal_norm]
  have moment : (∫⁻ x in closedBall 0 R, ‖L⁻¹ • u (L⁻¹ • x)‖ₑ ^ (2*d)) =
      ENNReal.ofReal (L⁻¹ ^ d) * I := by
    simp_rw [norm_scale, mul_pow]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne, change_space,
      ← mul_assoc, ← ENNReal.ofReal_pow invL.le, ← ENNReal.ofReal_mul (pow_nonneg invL.le _)]
    congr 2
    rw [two_mul, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hL.ne', one_pow, mul_one]
  rw [density_formula hd, density_formula hd, moment, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  congr 1
  rw [ENNReal.ofReal_rpow_of_pos (pow_pos invL d), ← Real.rpow_natCast,
    ← Real.rpow_mul invL.le, show (d:ℝ)*(2/(d:ℝ)) = 2 by
      have : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      field_simp]
  simp

private theorem time_preimage {K : ℝ} (hK : 0 < K) (H : ℝ) :
    (fun t : ℝ => K⁻¹ • t) ⁻¹' Ico 0 (H/K) = Ico 0 H := by
  ext t
  simp only [mem_preimage, mem_Ico, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hK, zero_mul,
    div_lt_div_iff_of_pos_right hK]

/-- Equality of critical actions, including possibly infinite values, on the
physical interior cylinder and its image in unit coordinates. -/
theorem action_scaled {d : ℕ} (hd : 0 < d) {L : ℝ} (hL : 0 < L)
    (R H : ℝ) (u : Euclidean.Velocity d) :
    (∫⁻ t in Ico 0 H, density R (fun x => L⁻¹ • u (t/L^2) (L⁻¹ • x))) =
      ∫⁻ s in Ico 0 (H/L^2), density (R/L) (u s) := by
  have hK := pow_pos hL 2
  have time := scale_integral (volume : Measure ℝ) hK (Ico 0 (H/L^2))
    (fun s => density (R/L) (u s))
  rw [time_preimage hK] at time
  simp only [Module.finrank_self, pow_one, smul_eq_mul, ← div_eq_inv_mul] at time
  simp_rw [density_scaled hd hL]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, time, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_pos.mpr hK).le, inv_mul_cancel₀ hK.ne', ENNReal.ofReal_one, one_mul]

/-- For the physical reconstruction of a unit-torus solution, the interior
action equals the unit-coordinate action on the spatial lift. -/
theorem action_physicalVelocity {d : ℕ} (hd : 0 < d) {L : ℝ} (hL : 0 < L)
    (R H : ℝ) (v : Physical.Velocity d) :
    (∫⁻ t in Ico 0 H, density R (ExpandingWindow.physicalVelocity L v t)) =
      ∫⁻ s in Ico 0 (H/L^2), density (R/L) (fun y => v s (Periodic.quotientPoint y)) :=
  action_scaled hd hL R H (fun s y => v s (Periodic.quotientPoint y))

/-- The recorded physical observation is exactly its unit-coordinate action. -/
theorem action_interiorVelocity {d : ℕ} (hd : 0 < d) {L : ℝ} (hL : 0 < L)
    (R H : ℝ) (v : Physical.Velocity d) :
    (∫⁻ t in Ico 0 H, Euclidean.serrinDensity (fun x => ExpandingWindow.interiorVelocity L R H v (t,x))) =
      ∫⁻ s in Ico 0 (H/L^2), density (R/L) (fun y => v s (Periodic.quotientPoint y)) := by
  rw [← action_physicalVelocity hd hL]
  apply setLIntegral_congr_fun measurableSet_Ico
  intro t ht
  apply congrArg (@Euclidean.serrinDensity d)
  funext x
  by_cases hx : x ∈ closedBall (0 : Euclidean.Space d) R
  · have htx : (t,x) ∈ Ico (0:ℝ) H ×ˢ closedBall 0 R := ⟨ht,hx⟩
    simp only [ExpandingWindow.interiorVelocity, indicator_of_mem htx, indicator_of_mem hx]
  · have htx : (t,x) ∉ Ico (0:ℝ) H ×ˢ closedBall 0 R := fun h => hx h.2
    simp only [ExpandingWindow.interiorVelocity, indicator_of_notMem htx, indicator_of_notMem hx]

end
end PriorityBase.BoxActionScaling
