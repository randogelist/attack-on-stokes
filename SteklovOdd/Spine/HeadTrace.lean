import Spine.WeightedHead
import Spine.TwoMode
import Spine.BandMass
import Spine.CosineFraction

/-! A two-dimensional upper certificate for the full variational profile.
The residual contributes one fifth, including the first two frequencies
at their reduced amplitudes. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem pairMass_nonneg {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (a b : ℝ) :
    0 ≤ pairMass t a b := by
  let v : Fin 2 → ℝ := ![a, b]
  obtain ⟨p, hp, hv⟩ := exists_band_extension v
  have h := mass_nonneg (symArcs t 2) (baseMode 1 p)
  rw [band_mass_eq_matrixMass ht hp, hv, twoMode_mass] at h
  exact h

theorem weightedHead_mass {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (a : ℕ →₀ ℝ) :
    bdryL2 (symArcs t 2) (baseMode 1 (weightedHead a)) =
      pairMass t (4 / 5 * a 0) (2 / 5 * a 1) := by
  rw [band_mass_eq_matrixMass ht (weightedHead_support a), twoMode_mass]
  change pairMass t (weightedHead a 0) (weightedHead a 1) = _
  rw [weightedHead_zero, weightedHead_one]

theorem oddCosRecip_of_head_bound {t L : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hL : 0 < L)
    (h : ∀ a b : ℝ, pairMass t (4 / 5 * a) (2 / 5 * b) ≤
      L * (Real.pi * (4 / 5 * a ^ 2 + 6 / 5 * b ^ 2))) :
    oddCosRecip t ≤ 1 / 5 + L := by
  have hp : (0 : ℝ) < 1 / 5 := by norm_num
  have hΓ : symArcs t 2 ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1
  rw [add_comm]
  apply oddCosRecip_le_of_mass ht (add_pos hL hp)
  intro a
  let g := a - weightedHead a
  let T := ∫ x in (0 : ℝ)..2 * Real.pi, (trigEval (baseMode 1 g) x) ^ 2
  have hu : bdryL2 (symArcs t 2) (baseMode 1 (weightedHead a)) ≤ L * headCost a := by
    rw [weightedHead_mass ht]
    exact h (a 0) (a 1)
  have hv : bdryL2 (symArcs t 2) (baseMode 1 g) ≤ (1 / 5) * (5 * T) := by
    rw [← mul_assoc, show (1 / 5 : ℝ) * 5 = 1 by norm_num, one_mul]
    let f (x : ℝ) := (trigEval (baseMode 1 g) x) ^ 2
    have hc : Continuous f := (analyticOnNhd_trigEval _).continuous.pow 2
    have hi : IntegrableOn f (Set.Ico (0 : ℝ) (2 * Real.pi)) volume :=
      hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
    unfold T
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_Ico_eq_integral_Ioc]
    exact setIntegral_mono_set hi (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ hx => hΓ hx)
  exact (band_mass_le_cost hΓ (weightedHead_split a) hL hp hu hv).trans
    (mul_le_mul_of_nonneg_left (weightedHead_energy a) (add_pos hL hp).le)

noncomputable def thirdFraction (t : ℝ) : ℝ :=
  t + Real.sin (3 * (Real.pi * t)) / (3 * Real.pi)

theorem first_scaled (t : ℝ) :
    cosineFraction t * Real.pi = Real.pi * t + Real.sin (Real.pi * t) := by
  rw [cosineFraction, add_mul, div_mul_cancel₀ _ Real.pi_pos.ne', mul_comm t]

theorem third_scaled (t : ℝ) :
    thirdFraction t * Real.pi = Real.pi * t + Real.sin (3 * (Real.pi * t)) / 3 := by
  rw [thirdFraction, add_mul, div_mul_eq_div_div, div_mul_cancel₀ _ Real.pi_pos.ne', mul_comm t]

theorem thirdFraction_nonneg {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ thirdFraction t := by
  have h := pairMass_nonneg ht 0 1
  rw [pairMass, ← third_scaled] at h
  exact nonneg_of_mul_nonneg_left (by linarith only [h] : 0 ≤ thirdFraction t * Real.pi)
    Real.pi_pos

/-- The gap to the two-mode trace bound is a nonnegative squared mass
evaluated on the rotated coefficient pair (3b,−a). -/
theorem head_trace_identity (t a b : ℝ) :
    ((4 / 5) * cosineFraction t + (2 / 15) * thirdFraction t) *
        (Real.pi * (4 / 5 * a ^ 2 + 6 / 5 * b ^ 2)) =
      pairMass t (4 / 5 * a) (2 / 5 * b) + (8 / 75) * pairMass t (3 * b) (-a) := by
  rw [← mul_assoc, add_mul, mul_assoc (4 / 5 : ℝ), mul_assoc (2 / 15 : ℝ),
    first_scaled, third_scaled, pairMass, pairMass]
  ring

theorem oddCosRecip_head_trace {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    oddCosRecip t ≤ 1 / 5 + (4 / 5) * cosineFraction t +
      (2 / 15) * (t + Real.sin (3 * (Real.pi * t)) / (3 * Real.pi)) := by
  rw [add_assoc]
  have hp := mul_pos (by norm_num : (0 : ℝ) < 4 / 5) (cosineFraction_bounds ht).1
  have hn := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 15) (thirdFraction_nonneg ht)
  apply oddCosRecip_of_head_bound ht (add_pos_of_pos_of_nonneg hp hn)
  intro a b
  rw [head_trace_identity]
  exact le_add_of_nonneg_right
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 75) (pairMass_nonneg ht _ _))

end SteklovOdd
