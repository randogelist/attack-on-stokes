import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualWA04Adapter_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ClassicalZeroCountPort_uncompiled

set_option autoImplicit false
noncomputable section

open Filter

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

theorem log_log_tendsto_atTop :
    Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

theorem log_log_log_tendsto_atTop :
    Tendsto
      (fun x : ℝ => Real.log (Real.log (Real.log x)))
      atTop atTop :=
  Real.tendsto_log_atTop.comp log_log_tendsto_atTop

/--
Classical reciprocal-zero mass asymptotics supply the sharp WA04 amplitude
upper law for the literal low-zero block.
-/
theorem criticalZeroSupport_to_actualLowZeroAmplitudeUpper
    (Z : CriticalZeroCountSupport) :
    ActualLowZeroAmplitudeUpper := by
  intro ε hε
  have hH :
      ∀ᶠ x : ℝ in atTop,
        max (2 : ℝ) (Z.threshold : ℝ) ≤
          Real.log (Real.log x) :=
    log_log_tendsto_atTop.eventually
      (eventually_ge_atTop (max (2 : ℝ) (Z.threshold : ℝ)))
  have hL :
      ∀ᶠ x : ℝ in atTop,
        max (1 : ℝ) (2 * Z.Cmass / ε) ≤
          Real.log (Real.log (Real.log x)) :=
    log_log_log_tendsto_atTop.eventually
      (eventually_ge_atTop
        (max (1 : ℝ) (2 * Z.Cmass / ε)))
  obtain ⟨X, hX⟩ := eventually_atTop.1 (hH.and hL)
  refine ⟨X, ?_⟩
  intro x hx
  obtain ⟨hHx, hLx⟩ := hX x hx
  let H := Real.log (Real.log x)
  let L := Real.log H
  have hH2 : (2 : ℝ) ≤ H :=
    (le_max_left _ _).trans hHx
  have hHZ : (Z.threshold : ℝ) ≤ H :=
    (le_max_right _ _).trans hHx
  have hL1 : (1 : ℝ) ≤ L := by
    dsimp [L, H]
    exact (le_max_left _ _).trans hLx
  have hLC : 2 * Z.Cmass / ε ≤ L := by
    dsimp [L, H]
    exact (le_max_right _ _).trans hLx
  have hHpos : 0 < H := lt_trans (by norm_num) hH2
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hheight :
      actualLowZeroHeight x = H := by
    unfold actualLowZeroHeight
    exact max_eq_right hH2
  have htriple :
      actualTripleLogSquare x = L ^ 2 := by
    unfold actualTripleLogSquare
    dsimp [L, H]
    rfl
  have herr := Z.reciprocal_mass_error H hHZ
  have hupper :
      criticalReciprocalMass H ≤
        L ^ 2 / (2 * Real.pi) +
          Z.Cmass * (1 + L) := by
    have hu := (abs_le.mp herr).2
    have habs : |Real.log H| = Real.log H := by
      exact abs_of_nonneg (Real.log_nonneg (by linarith))
    rw [habs] at hu
    simpa [L] using hu
  have hlin : 1 + L ≤ 2 * L := by linarith
  have herrsmall :
      Z.Cmass * (1 + L) / L ^ 2 ≤ ε := by
    have hC : 0 ≤ Z.Cmass := Z.Cmass_nonneg
    have hfirst :
        Z.Cmass * (1 + L) / L ^ 2 ≤
          2 * Z.Cmass / L := by
      have hh := mul_le_mul_of_nonneg_left hlin hC
      rw [div_le_iff₀ (sq_pos_of_pos hLpos)]
      field_simp [hLpos.ne']
      nlinarith
    have hsecond : 2 * Z.Cmass / L ≤ ε := by
      have hmul :
          2 * Z.Cmass ≤ ε * L := by
        have := mul_le_mul_of_nonneg_left hLC hε.le
        field_simp [hε.ne'] at this
        simpa [mul_assoc, mul_comm, mul_left_comm] using this
      exact (div_le_iff₀ hLpos).2 hmul
    exact hfirst.trans hsecond
  unfold actualLowZeroAmplitude
  rw [hheight, htriple]
  have hdiv :
      criticalReciprocalMass H / L ^ 2 ≤
        (L ^ 2 / (2 * Real.pi) +
          Z.Cmass * (1 + L)) / L ^ 2 :=
    div_le_div_of_nonneg_right hupper (sq_nonneg L)
  calc
    criticalReciprocalMass H / L ^ 2
      ≤
        (L ^ 2 / (2 * Real.pi) +
          Z.Cmass * (1 + L)) / L ^ 2 := hdiv
    _ =
        montgomeryConstant +
          Z.Cmass * (1 + L) / L ^ 2 := by
      unfold montgomeryConstant
      field_simp [hLpos.ne']
      ring
    _ ≤ montgomeryConstant + ε := by
      linarith

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
