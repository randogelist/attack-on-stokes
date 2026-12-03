import XRegular.QFAH1Window

/-! On each prescribed finite horizon the nonlinear whole-space equation has
a common existence and uniqueness ball for sufficiently small physical H¹ data. -/
namespace AttackOnStokes.QFAEquivalence3

open MeasureTheory Set MethbokeAddon.QuasiFeffermanA
open scoped Interval Topology

/-- At fixed horizon, decreasing the radius makes the nonlinear Duhamel map
one-half Lipschitz. Both components use the same path norm and radius. -/
private theorem exists_small_restart_ball {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    ∃ R : ℝ, 0 < R ∧ RestartDuhamelHalfBound hν R T := by
  let B := fun p : ℝ => ∫ z in (0 : ℝ)..1, z ^ p * (1 - z) ^ (-(1 / 4) : ℝ)
  let A := Real.sqrt (3 * (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 : ℝ)) *
    (ν / 2) ^ (-(3 / 4) : ℝ)
  let K := 3 * ‖physicalH1SigmaL6‖
  let valueCoeff := fun t : ℝ => t ^ (3 / 4 : ℝ) * B 0 +
    (3 * (Real.sqrt ν)⁻¹) * t ^ (1 / 4 : ℝ) * B (-(1/2))
  let gradCoeff := fun t : ℝ => t ^ (1 / 4 : ℝ) * (A * B (-(3/4)))
  let coeff := fun t : ℝ => max (K * valueCoeff t) (K * gradCoeff t)
  have hc : Continuous coeff := by
    dsimp only [coeff, valueCoeff, gradCoeff]
    fun_prop (disch := norm_num)
  obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hc.continuousOn
  let M := |coeff s| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let R := (4 * M)⁻¹
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨R, hR, ?_⟩
  intro x y hx hy t ht
  have hcoeff : coeff t ≤ M :=
    (hs (show t ∈ Icc 0 T from ⟨ht.1.le, ht.2⟩)).trans
      ((le_abs_self _).trans (by dsimp [M]; linarith))
  have small : (‖x‖ + ‖y‖) * M ≤ 1/2 := calc
    _ ≤ (R + R) * M := mul_le_mul_of_nonneg_right (add_le_add hx hy) hM.le
    _ = _ := by dsimp [R]; field_simp; ring
  have bound (c : ℝ) (hc : K * c ≤ M) :
      (K * (‖x‖ + ‖y‖) * ‖x-y‖) * c ≤ (1/2) * ‖x-y‖ := by
    calc
      _ = ((‖x‖ + ‖y‖) * (K*c)) * ‖x-y‖ := by ring
      _ ≤ ((‖x‖ + ‖y‖) * M) * ‖x-y‖ := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right small (norm_nonneg (x-y))
  have hw := restartDuhamel_sub_bounds (T := T) (t := t) hν ht.1 ht.2 x y
  refine ⟨hw.1.trans (bound _ ((le_max_left _ _).trans hcoeff)), ?_⟩
  intro j
  apply ((hw.2 j).2).trans
  calc
    _ = (K * (‖x‖ + ‖y‖) * ‖x-y‖) * gradCoeff t := by dsimp only [gradCoeff, K, A, B]; ring
    _ ≤ _ := bound _ ((le_max_right _ _).trans hcoeff)

set_option maxHeartbeats 3200000 in
/-- For every positive viscosity and prescribed positive horizon, a positive
ball of original solenoidal H¹ data admits nonlinear physical mild paths on
that full interval. The fixed point is unique in one common path ball. -/
theorem small_data_mild_on_horizon {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    ∃ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ d : PhysicalH1Sigma, ‖d‖ ≤ ε →
      UniqueH1MildOn hν hT d R := by
  obtain ⟨R, hR, hhalf⟩ := exists_small_restart_ball hν hT
  let F := max 1 (Real.sqrt (3 * (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 : ℝ)) *
    ν ^ (-(1/4) : ℝ))
  have hF : 0 < F := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨R / (2*F), by positivity, R, hR, ?_⟩
  intro d hd
  have hfree : ‖freeHeatRestartPath hν T d‖ ≤ R/2 := by
    apply (norm_freeHeatRestartPath_le hν T d).trans
    change F * ‖d‖ ≤ R/2
    have := (le_div_iff₀ (by positivity : 0 < 2 * F)).mp hd
    linarith
  have htwice : 2 * (R / 2) = R := by ring
  have hhalf' : RestartDuhamelHalfBound hν (2 * (R/2)) T := by simpa only [htwice] using hhalf
  obtain ⟨x, ⟨hx, he⟩, unique⟩ :=
    @exists_unique_sub_half_contraction ↥(PhysicalRestartPath T) _ (physicalRestartPathComplete T)
      (R/2) (by positivity) (freeHeatRestartPath hν T d) hfree
      (restartDuhamelPath (T := T) hν) (restartDuhamelPath_zero (T := T) hν)
      (norm_restartDuhamelPath_sub_le (T := T) hν hhalf')
  simp only [htwice] at hx unique
  exact ⟨x, ⟨hx, he, h1_mild_initial (d := d) (x := x) (hν := hν) hT he⟩, fun y hy => unique y ⟨hy.1, hy.2.1⟩⟩

end AttackOnStokes.QFAEquivalence3
