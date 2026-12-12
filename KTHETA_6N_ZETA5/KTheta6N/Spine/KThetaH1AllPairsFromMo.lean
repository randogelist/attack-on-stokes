import KTheta6N.Spine.EnergyCurveBounds
import KTheta6N.Spine.KThetaH1MoArcsineAtoms

/-!
# All ordered KTheta atom pairs: direct Mo adaptation

UNCOMPILED RESEARCH CANDIDATE. This file has not been run through Lean and
has no axiom-audit evidence. The local Mo circle and arcsine ports and their
Mathlib prerequisites must first compile in the user's Lean 4.33.0
environment. This file attempts the product
integrability needed by the actual KTheta zero-mass energy theorem; it does
not prove the comparison-energy formula, the potential cap, or H1.

The radius is assumed strictly positive because the Mo circle bound is
stated that way. This is sufficient for the H1 smoothing radius. No
assumption of separation between any two curves is used.
-/

open MeasureTheory Set Real intervalIntegral Filter Topology

namespace KTheta.H1AllPairsFromMo
noncomputable section

/-! The following two generic estimates are adapted from the same
Apache-2.0 Mo `Apery/EnergyAtoms.lean` snapshot; they do not mention its
sixteen comparison arcs. -/

/-- Absolute logarithmic section estimate for a positive-radius circle. -/
theorem circle_point_abs_log_le (z c : ℂ) {eps : ℝ} (heps : 0 < eps) :
    ∫ θ in (0:ℝ)..2*Real.pi, |Real.log ‖z - circleMap c eps θ‖| ≤
      2*Real.pi*|Real.log eps| +
        4*Real.pi*Real.log (1 + ‖(z-c)/eps‖) := by
  have heps' : (eps : ℂ) ≠ 0 := by exact_mod_cast heps.ne'
  have hfac : ∀ θ, ‖z - circleMap c eps θ‖ =
      eps * ‖circleMap 0 1 θ - (z-c)/eps‖ := by
    intro θ
    have e : z - circleMap c eps θ =
        -((eps : ℂ) * (circleMap 0 1 θ - (z-c)/eps)) := by
      simp only [circleMap, Complex.ofReal_one, one_mul, zero_add]
      field_simp
      ring
    rw [e, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos heps]
  have hpt : ∀ θ, |Real.log ‖z - circleMap c eps θ‖| ≤
      |Real.log eps| + |Real.log ‖circleMap 0 1 θ - (z-c)/eps‖| := by
    intro θ
    rw [hfac]
    by_cases h0 : ‖circleMap 0 1 θ - (z-c)/eps‖ = 0
    · rw [h0, mul_zero, Real.log_zero, abs_zero]; positivity
    · rw [Real.log_mul heps.ne' h0]; exact abs_add_le _ _
  have hi : IntervalIntegrable (fun θ => |Real.log ‖z - circleMap c eps θ‖|)
      volume 0 (2*Real.pi) := by
    have h := (H1MoCirclePort.circle_log_integrable c z eps).abs
    refine h.congr ?_
    intro θ hθ
    simp only [norm_sub_rev]
  calc
    (∫ θ in (0:ℝ)..2*Real.pi, |Real.log ‖z - circleMap c eps θ‖|)
        ≤ ∫ θ in (0:ℝ)..2*Real.pi,
          (|Real.log eps| + |Real.log ‖circleMap 0 1 θ - (z-c)/eps‖|) :=
      integral_mono_on (by positivity) hi
        (intervalIntegrable_const.add
          (H1MoCirclePort.circle_log_integrable 0 _ 1).abs)
        (fun θ _ => hpt θ)
    _ = 2*Real.pi*|Real.log eps| +
          ∫ θ in (0:ℝ)..2*Real.pi,
            |Real.log ‖circleMap 0 1 θ - (z-c)/eps‖| := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (H1MoCirclePort.circle_log_integrable 0 _ 1).abs,
        intervalIntegral.integral_const]
      simp
    _ ≤ _ := by linarith [H1MoCirclePort.abs_log_circle_integral_le ((z-c)/eps)]

/-- A crude bound for either square root arising in the Mo arc factorization. -/
theorem norm_root_le {z sq : ℂ} (hsq : sq^2 = z^2 - 1) :
    ‖sq‖ ≤ ‖z‖ + 1 := by
  have h1 : ‖sq‖^2 = ‖z^2 - 1‖ := by rw [← norm_pow, hsq]
  have h2 : ‖z^2 - 1‖ ≤ ‖z‖^2 + 1 := by
    calc
      ‖z^2 - 1‖ ≤ ‖z^2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖^2 + 1 := by rw [norm_pow, norm_one]
  nlinarith [norm_nonneg sq, norm_nonneg z]

/-- Midpoint and half-length of the frozen comparison interval. -/
def arcHalf (j : Fin 10) : ℝ := (MoEnergyAmend.comparisonRadius j)^2 / 2

theorem arcHalf_pos (j : Fin 10) : 0 < arcHalf j := by
  have hr := FirstEnergy.comparisonRadius_pos j
  unfold arcHalf
  positivity

/-- The actual node curve has the same parametrization as Mo's circle map. -/
theorem node_curve_eq (n : ℕ) (x : Fin (6*n) → ℝ) (eps θ : ℝ)
    (i : Fin (6*n)) :
    MoEnergyAmend.atomCurve n x eps (Sum.inl i) θ =
      circleMap (((x i)^2 : ℝ) : ℂ) eps θ := by
  simp only [MoEnergyAmend.atomCurve, Sum.elim_inl, circleMap,
    Complex.ofReal_pow]

/-- The actual comparison curve is the generic Mo arcsine curve with
midpoint and half-length `r_j²/2`. -/
theorem comparison_curve_eq (n : ℕ) (x : Fin (6*n) → ℝ) (eps θ : ℝ)
    (j : Fin 10) :
    MoEnergyAmend.atomCurve n x eps (Sum.inr j) θ =
      H1MoArcsinePort.arcCurve (arcHalf j) (arcHalf j) θ := by
  simp only [MoEnergyAmend.atomCurve, Sum.elim_inr, H1MoArcsinePort.arcCurve, arcHalf]
  congr 1
  ring

/-- Every actual atom admits an integrable logarithmic section against any
fixed complex point. -/
theorem atom_point_integrable (n : ℕ) (x : Fin (6*n) → ℝ)
    {eps : ℝ} (heps : 0 < eps) (k : Fin (6*n) ⊕ Fin 10) (z : ℂ) :
    IntervalIntegrable
      (fun θ => Real.log ‖z - MoEnergyAmend.atomCurve n x eps k θ‖)
      volume 0 (2*Real.pi) := by
  cases k with
  | inl i =>
      have h := H1MoCirclePort.circle_log_integrable (((x i)^2 : ℝ) : ℂ) z eps
      refine h.congr ?_
      intro θ hθ
      change Real.log ‖circleMap (((x i)^2 : ℝ) : ℂ) eps θ - z‖ =
        Real.log ‖z - MoEnergyAmend.atomCurve n x eps (Sum.inl i) θ‖
      rw [node_curve_eq]
      exact congrArg Real.log (norm_sub_rev _ _)
  | inr j =>
      have h := H1MoArcsinePort.arc_log_integrable (z := z) (m := arcHalf j)
        (r := arcHalf j) (arcHalf_pos j)
      refine h.congr ?_
      intro θ hθ
      change Real.log ‖z - H1MoArcsinePort.arcCurve (arcHalf j) (arcHalf j) θ‖ =
        Real.log ‖z - MoEnergyAmend.atomCurve n x eps (Sum.inr j) θ‖
      rw [comparison_curve_eq]

/-- A uniform absolute-section bound for each actual atom when its argument
ranges over an arbitrary bounded complex set. This follows the two cases of
Mo's `atom_point_abs_log_le`, but uses the actual KTheta ten-arc data. -/
theorem atom_point_abs_log_bound (n : ℕ) (x : Fin (6*n) → ℝ)
    {eps : ℝ} (heps : 0 < eps) (k : Fin (6*n) ⊕ Fin 10)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ R →
      (∫ θ in (0:ℝ)..2*Real.pi,
        |Real.log ‖z - MoEnergyAmend.atomCurve n x eps k θ‖|) ≤ C := by
  cases k with
  | inl i =>
      let c : ℝ := (x i)^2
      refine ⟨2 * Real.pi * |Real.log eps| + 4 * Real.pi * ((R + |c|) / eps),
        fun z hz => ?_⟩
      have h := circle_point_abs_log_le z (c : ℂ) heps
      have hsec :
          (∫ θ in (0:ℝ)..2*Real.pi,
            |Real.log ‖z - MoEnergyAmend.atomCurve n x eps (Sum.inl i) θ‖|) ≤
              2 * Real.pi * |Real.log eps| +
                4 * Real.pi * Real.log (1 + ‖(z - (c : ℂ)) / eps‖) := by
        simpa only [node_curve_eq, c] using h
      refine hsec.trans ?_
      have hlog : Real.log (1 + ‖(z - (c : ℂ)) / eps‖) ≤
          ‖(z - (c : ℂ)) / eps‖ := by
        have ht := Real.log_le_sub_one_of_pos
          (show 0 < 1 + ‖(z - (c : ℂ)) / eps‖ by positivity)
        linarith
      have harg : ‖(z - (c : ℂ)) / eps‖ ≤ (R + |c|) / eps := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos heps]
        apply div_le_div_of_nonneg_right _ heps.le
        calc
          ‖z - (c : ℂ)‖ ≤ ‖z‖ + ‖(c : ℂ)‖ := norm_sub_le _ _
          _ ≤ R + |c| := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
      nlinarith [Real.pi_pos]
  | inr j =>
      let r := arcHalf j
      have hr : 0 < r := arcHalf_pos j
      refine ⟨2 * Real.pi * |Real.log (r / 2)| +
          8 * Real.pi * (2 * ((R + |r|) / r) + 1), fun z hz => ?_⟩
      let sq : ℂ := (((z - (r : ℂ)) / r) ^ 2 - 1) ^ ((2 : ℕ) : ℂ)⁻¹
      have hsq : sq ^ 2 = ((z - (r : ℂ)) / r) ^ 2 - 1 := by
        dsimp [sq]
        exact Complex.cpow_nat_inv_pow _ two_ne_zero
      have h := H1MoArcsinePort.arc_abs_log_integral_le (z := z) (m := r) (r := r) hr hsq
      have hsec :
          (∫ θ in (0:ℝ)..2*Real.pi,
            |Real.log ‖z - MoEnergyAmend.atomCurve n x eps (Sum.inr j) θ‖|) ≤
          2 * Real.pi * |Real.log (r / 2)| +
            4 * Real.pi * Real.log (1 + ‖(z - (r : ℂ)) / r + sq‖) +
            4 * Real.pi * Real.log (1 + ‖(z - (r : ℂ)) / r - sq‖) := by
        simpa only [comparison_curve_eq, r] using h
      refine hsec.trans ?_
      have hzeta : ‖(z - (r : ℂ)) / r‖ ≤ (R + |r|) / r := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
        apply div_le_div_of_nonneg_right _ hr.le
        calc
          ‖z - (r : ℂ)‖ ≤ ‖z‖ + ‖(r : ℂ)‖ := norm_sub_le _ _
          _ ≤ R + r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]; linarith
      have hs := norm_root_le hsq
      have hplus : Real.log (1 + ‖(z - (r : ℂ)) / r + sq‖) ≤
          2 * ((R + |r|) / r) + 1 := by
        have hlog := Real.log_le_sub_one_of_pos
          (show 0 < 1 + ‖(z - (r : ℂ)) / r + sq‖ by positivity)
        have hnorm := norm_add_le ((z - (r : ℂ)) / r) sq
        linarith
      have hminus : Real.log (1 + ‖(z - (r : ℂ)) / r - sq‖) ≤
          2 * ((R + |r|) / r) + 1 := by
        have hlog := Real.log_le_sub_one_of_pos
          (show 0 < 1 + ‖(z - (r : ℂ)) / r - sq‖ by positivity)
        have hnorm := norm_sub_le ((z - (r : ℂ)) / r) sq
        linarith
      nlinarith [Real.pi_pos]

/-- Measurability of the actual pair kernel on the parameter plane. -/
theorem measurable_atom_kernel (n : ℕ) (x : Fin (6*n) → ℝ) (eps : ℝ)
    (k l : Fin (6*n) ⊕ Fin 10) :
    Measurable (fun p : ℝ × ℝ => Real.log ‖
      MoEnergyAmend.atomCurve n x eps k p.1 -
      MoEnergyAmend.atomCurve n x eps l p.2‖) := by
  apply Real.measurable_log.comp
  exact (continuous_norm.comp
    (((MoEnergyAmend.atomCurve_continuous n x eps k).comp continuous_fst).sub
     ((MoEnergyAmend.atomCurve_continuous n x eps l).comp continuous_snd))).measurable

/-- Candidate exact all-ordered-pairs product integrability. -/
theorem atom_pair_integrable (n : ℕ) (x : Fin (6*n) → ℝ)
    {eps : ℝ} (heps : 0 < eps) (k l : Fin (6*n) ⊕ Fin 10) :
    Integrable (fun p : ℝ × ℝ => Real.log ‖
      MoEnergyAmend.atomCurve n x eps k p.1 -
      MoEnergyAmend.atomCurve n x eps l p.2‖)
      (Stage3.Arch.ZeroMass.μcirc.prod Stage3.Arch.ZeroMass.μcirc) := by
  have hR := FirstEnergy.curveBound_nonneg n x eps
  obtain ⟨C, hC⟩ := atom_point_abs_log_bound n x heps l hR
  have hmeas := (measurable_atom_kernel n x eps k l).aestronglyMeasurable
    (μ := Stage3.Arch.ZeroMass.μcirc.prod Stage3.Arch.ZeroMass.μcirc)
  rw [integrable_prod_iff hmeas]
  constructor
  · filter_upwards with θ
    have hi := atom_point_integrable n x heps l (MoEnergyAmend.atomCurve n x eps k θ)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hi
  · refine Integrable.mono' (integrable_const C) hmeas.norm.integral_prod_right' ?_
    filter_upwards with θ
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hc := hC (MoEnergyAmend.atomCurve n x eps k θ)
      (FirstEnergy.atomCurve_bound n x eps k θ)
    rw [intervalIntegral.integral_of_le (by positivity)] at hc
    simpa [Real.norm_eq_abs, Stage3.Arch.ZeroMass.μcirc] using hc

end
end KTheta.H1AllPairsFromMo
