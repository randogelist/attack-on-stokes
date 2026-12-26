import HLChan.Spine.MeanSquare

/-!
# Fixed-pattern limit

The single exponent ε = 1/2 is sufficient. The squared normalized
error is bounded by a constant times (x+1)^(-1/2).
-/

set_option autoImplicit false
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Topology

namespace MasterPackage.HardyLittlewood

theorem chanError_normalized (h : CX_CHAN_MS) (H : ShiftPattern)
    (hk : 2 ≤ H.shifts.card) :
    Tendsto (fun x : ℕ => chanError H x / ((x + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  obtain ⟨D, hD⟩ := chanError_sq_bound h H hk (ε := 1 / 2) (by norm_num)
  have ht : Tendsto (fun x : ℕ => ((x + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hu : Tendsto (fun x : ℕ => |D| * ((x + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    have hr := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp ht
    simpa only [Function.comp_def, mul_zero] using hr.const_mul |D|
  have hs : Tendsto (fun x : ℕ => (chanError H x / ((x + 1 : ℕ) : ℝ)) ^ 2)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun x => sq_nonneg _) ?_
    filter_upwards [hD] with x hx
    let y : ℝ := ((x + 1 : ℕ) : ℝ)
    have hy : 0 < y := by unfold y; positivity
    have hxy : (x : ℝ) ≤ y := by
      unfold y
      exact_mod_cast Nat.le_succ x
    have hp : (x : ℝ) ^ (1 + (1 / 2 : ℝ)) ≤ y ^ (1 + (1 / 2 : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hxy (by norm_num)
    have hr : y ^ (1 + (1 / 2 : ℝ)) = y ^ (-(1 / 2 : ℝ)) * y ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_add hy]
      norm_num
    change (chanError H x / y) ^ 2 ≤ |D| * y ^ (-(1 / 2 : ℝ))
    rw [div_pow]
    apply (div_le_iff₀ (pow_pos hy 2)).mpr
    calc
      _ ≤ D * (x : ℝ) ^ (1 + (1 / 2 : ℝ)) := hx
      _ ≤ |D| * y ^ (1 + (1 / 2 : ℝ)) :=
        mul_le_mul (le_abs_self D) hp (Real.rpow_nonneg (Nat.cast_nonneg _) _) (abs_nonneg _)
      _ = _ := by rw [hr, mul_assoc]
  have ha := (Real.continuous_sqrt.tendsto 0).comp hs
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero,
    Real.norm_eq_abs] using ha

/-- Convert the positive-shift estimate back to the project's inclusive prefix. -/
theorem chan_weighted_limit (h : CX_CHAN_MS) (H : ShiftPattern)
    (hk : 2 ≤ H.shifts.card) :
    Tendsto (fun X : ℕ => H.weightedCorrelation X / (X : ℝ))
      atTop (𝓝 H.singularSeries) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hc : Tendsto (fun x : ℕ =>
      (H.toAffineSystem.mangoldtProduct 1 - H.singularSeries) / ((x + 1 : ℕ) : ℝ))
      atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat
      (H.toAffineSystem.mangoldtProduct 1 - H.singularSeries)).comp (tendsto_add_atTop_nat 1)
  have hσ : Tendsto (fun _ : ℕ => H.singularSeries) atTop (𝓝 H.singularSeries) :=
    tendsto_const_nhds
  have hl := ((chanError_normalized h H hk).add hc).add hσ
  rw [zero_add, zero_add] at hl
  refine hl.congr' (Eventually.of_forall ?_)
  intro x
  change chanError H x / ((x + 1 : ℕ) : ℝ) +
      (H.toAffineSystem.mangoldtProduct 1 - H.singularSeries) / ((x + 1 : ℕ) : ℝ) +
      H.singularSeries = H.weightedCorrelation (x + 1) / ((x + 1 : ℕ) : ℝ)
  simp only [chanError_eq, Nat.cast_add, Nat.cast_one]
  have hx : (x : ℝ) + 1 ≠ 0 := by positivity
  field_simp <;> ring

end MasterPackage.HardyLittlewood
