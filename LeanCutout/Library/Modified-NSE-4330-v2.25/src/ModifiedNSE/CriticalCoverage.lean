import ModifiedNSE.NativeCoverage
import QuasiFeffermanB.CaloricNumericalAdmission
import QuasiFeffermanB.CaloricAdmission
import QuasiFeffermanB.TailRegularity

/-! Global classical coverage for smooth data below the native critical Fourier threshold. -/

set_option autoImplicit false

namespace ModifiedNSE.NativeCoverage
noncomputable section

open Set MeasureTheory SingularClosure QuasiFeffermanB MethbokeAddon.WeakFouriermanB
open scoped ENNReal Interval

/-- The half-energy test is imposed on the original datum. The global pair is
smooth up to time zero and has that datum as its initial velocity. -/
theorem regular3_of_criticalHalfEnergy_lt (ν : ℝ) (hν : 0 < ν)
    (a : Field) (ha : SmoothSigmaZero a)
    (hsmall : physicalHalfEnergy a < ENNReal.ofReal (2 * Real.pi * ν ^ 2)) :
    Native.Regular3 ν a := by
  obtain ⟨R⟩ := EXACT_H1_ADMISSION_UNCONDITIONAL ν hν a (fderiv ℝ a)
    (physicalH1_of_smooth_periodic a ha.smooth ha.periodic)
    (smooth_datum_energySigmaZero ha) hsmall
  let T := localGalerkinTime ν (physicalDissipation a)
  have hT : 0 < T := localGalerkinTime_pos hν (physical_dissipation_nonneg a)
  obtain ⟨u, p, front⟩ := local_initial_classical_front_exists ν (physicalDissipation a)
    hν (physical_dissipation_nonneg a) a ha le_rfl
  have hfront : InitialClassicalFront ν T a u p := front
  obtain ⟨w, G, hw, _, hwfront⟩ := initial_front_original_leray_hopf ν T a u p hfront hν hT
  have href := POSITIVE_FLOW_LH_COMPARISON_OF_TRACE_AND_SERRIN ν hν
    (criticalL2Representative a) R.flow R.trace R.serrin w G hw
  let δ := T / 2
  have hδ : 0 < δ := half_pos hT
  have hδT : δ < T := half_lt_self hT
  obtain ⟨v, q, tail, hwtail⟩ := HAS_SMOOTH_TAIL_OF_POSITIVE_FLOW (u := w) R.flow 0 δ
    (le_refl 0) hδ (fun t ht => by simpa only [sub_zero] using href t ht)
  have hoverlap := finite_cap_tail_overlap_of_same_path_ae ν T δ a u v w p q
    hfront tail hδ.le
    (fun t ht => hwfront t ⟨hδ.trans ht.1, ht.2⟩)
    (fun t ht => hwtail t ht.1.le)
  obtain ⟨U, P, hglobal, _⟩ := finite_cap_gluing ν T δ a u v p q
    hfront tail hδ.le hδT hoverlap.1 hoverlap.2
  exact ⟨U, P, hglobal⟩

theorem mem_physicalClass_of_criticalHalfEnergy_lt (ν : ℝ) (hν : 0 < ν)
    (a : Field) (ha : SmoothSigmaZero a)
    (hsmall : physicalHalfEnergy a < ENNReal.ofReal (2 * Real.pi * ν ^ 2)) :
    a ∈ physicalClass ν :=
  ⟨ha, (NativeAssembly.regular3_iff_torusFourierFinite ν hν a ha).mp
    (regular3_of_criticalHalfEnergy_lt ν hν a ha hsmall)⟩

/-- One finite enstrophy bound works for every canonical cutoff and every
nonnegative time. Finite-dimensional uniqueness identifies the two projected
initial data in the caloric estimate. -/
theorem canonical_uniform_of_criticalHalfEnergy_lt (ν : ℝ) (hν : 0 < ν)
    (a : Field) (ha : SmoothSigmaZero a)
    (hsmall : physicalHalfEnergy a < ENNReal.ofReal (2 * Real.pi * ν ^ 2)) :
    ∃ B : ℝ, ∀ (N : ℕ) (t : ℝ), 0 ≤ t →
      spectralSquare (cutoffModes N) (canonicalCoefficients ν hν a ha N t) ≤ B := by
  have hv := physicalH1_of_smooth_periodic a ha.smooth ha.periodic
  have hz := smoothSigmaZero_fourier_meanZero ha
  let b : CriticalSobolev 2 := physicalH1SobolevDatum hv hz
  have hc : criticalCoeff 2 b = datumFourierCoeff a := physicalH1SobolevDatum_coeff hv hz
  have hreal : SpectralReality (criticalCoeff 2 b) := by
    rw [hc]
    exact datumFourierCoeff_reality a
  have hsol : SpectralSolenoidal (criticalCoeff 2 b) := by
    rw [hc]
    exact smoothSigmaZero_fourier_solenoidal ha
  have hzero : SpectralMeanZero (criticalCoeff 2 b) := by
    rw [hc]
    exact hz
  have hnorm : ‖criticalSobolevLower 1 2 (by norm_num) b‖ ^ 2 < 2 * Real.pi * ν ^ 2 := by
    rw [show ‖criticalSobolevLower 1 2 (by norm_num) b‖ ^ 2 = (physicalHalfEnergy a).toReal
      from physicalH1SobolevDatum_half_norm_sq hv hz]
    have h := (ENNReal.toReal_lt_toReal (physicalH1_halfEnergy_ne_top hv)
      ENNReal.ofReal_ne_top).2 hsmall
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ 2 * Real.pi * ν ^ 2 by positivity)] using h
  obtain ⟨S, hS⟩ := SPECTRAL_H1_CALORIC_BUDGET ν hν b hreal hsol hzero hnorm
  refine ⟨‖b‖ ^ 2 * Real.exp (S / ν), ?_⟩
  intro N t ht
  let g := canonicalGalerkinSolution ν hν a ha N
  let v := criticalGalerkinSolution ν hν.le (criticalCoeff 2 b) hreal hsol N
  have hinit : g.coeff 0 = cutoffCoeff N (criticalCoeff 2 b) := by
    rw [hc]
    funext k i
    exact g.initial k i
  have heq : v.coeff t = g.coeff t :=
    criticalGalerkinSolution_unique ν hν.le (criticalCoeff 2 b) hreal hsol N g hinit ht
  have hacc := CALORIC_H1_GALERKIN_ENSTROPHY_ACCUMULATION ν hν b hreal S hS
    t ht N v t ⟨ht, le_rfl⟩
  have hI : 0 ≤ ∫ r in (0 : ℝ)..t, coefficientLaplacianSquare N (v.coeff r) :=
    intervalIntegral.integral_nonneg_of_forall ht (fun r => coefficientLaplacianSquare_nonneg N (v.coeff r))
  rw [spectralSquare_three_eq_dissipation]
  change coefficientDissipation N (g.coeff t) ≤ _
  rw [← heq]
  exact (le_add_of_nonneg_right (mul_nonneg hν.le hI)).trans hacc

theorem mem_fourierClass_of_criticalHalfEnergy_lt (ν : ℝ) (hν : 0 < ν)
    (a : Field) (ha : SmoothSigmaZero a)
    (hsmall : physicalHalfEnergy a < ENNReal.ofReal (2 * Real.pi * ν ^ 2)) :
    a ∈ fourierClass ν hν := by
  obtain ⟨B, hB⟩ := canonical_uniform_of_criticalHalfEnergy_lt ν hν a ha hsmall
  refine ⟨ha, (CoefficientCriterion.boundedOn_iff _ _ _).mpr (cofinalPeakBound_of_peakBound ?_)⟩
  exact ⟨B, fun N t ht _ => hB N t ht⟩

/-- Only the complementary half-energy class remains in the native physical coverage test. -/
theorem nseB_iff_physicalClass_above_critical (ν : ℝ) (hν : 0 < ν) :
    MethbokeAddon.EhrenfestObstruction.NSE_B ν ↔
      ∀ a : Field, SmoothSigmaZero a →
        ENNReal.ofReal (2 * Real.pi * ν ^ 2) ≤ physicalHalfEnergy a → a ∈ physicalClass ν := by
  constructor
  · intro hb a ha _
    exact ⟨ha, (NativeAssembly.regular3_iff_torusFourierFinite ν hν a ha).mp (hb a ha)⟩
  · intro h a ha
    by_cases hs : physicalHalfEnergy a < ENNReal.ofReal (2 * Real.pi * ν ^ 2)
    · exact regular3_of_criticalHalfEnergy_lt ν hν a ha hs
    · exact (NativeAssembly.regular3_iff_torusFourierFinite ν hν a ha).mpr
        (h a ha (le_of_not_gt hs)).2

end
end ModifiedNSE.NativeCoverage
