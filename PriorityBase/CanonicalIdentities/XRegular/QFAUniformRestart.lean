import XRegular.QFAH1Window

/-! Uniform local mild existence on bounded physical H¹ data, with a restart
window crossing any finite endpoint approached with bounded enstrophy. -/
namespace AttackOnStokes.QFAEquivalence3

open MeasureTheory Set MethbokeAddon.QuasiFeffermanA QFA.Representation

/-- All data in a fixed H¹ ball admit the same positive mild lifespan and
the same path ball of uniqueness. -/
theorem bounded_h1_data_common_window {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M) :
    ∃ T : ℝ, ∃ hT : 0 < T, ∃ B : ℝ, 0 ≤ B ∧
      ∀ d : PhysicalH1Sigma, ‖d‖ ≤ M → UniqueH1MildOn hν hT d B := by
  let F := max 1 (Real.sqrt (3 * (SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2 : ℝ)) *
    ν ^ (-(1/4) : ℝ))
  have hF : 0 ≤ F := zero_le_one.trans (le_max_left _ _)
  let L := F * M
  have hL : 0 ≤ L := mul_nonneg hF hM
  obtain ⟨T, hT, half⟩ := exists_restartDuhamel_half_bound hν (2 * L)
  refine ⟨T, hT, 2 * L, mul_nonneg (by norm_num) hL, ?_⟩
  intro d hd
  have free : ‖freeHeatRestartPath hν T d‖ ≤ L :=
    (norm_freeHeatRestartPath_le hν T d).trans (mul_le_mul_of_nonneg_left hd hF)
  obtain ⟨x, ⟨hx, he⟩, unique⟩ :=
    @exists_unique_sub_half_contraction ↥(PhysicalRestartPath T) _ (physicalRestartPathComplete T)
      L hL (freeHeatRestartPath hν T d) free
      (restartDuhamelPath (T := T) hν) (restartDuhamelPath_zero (T := T) hν)
      (norm_restartDuhamelPath_sub_le (T := T) hν half)
  exact ⟨x, ⟨hx, he, h1_mild_initial hT he⟩, fun y hy => unique y ⟨hy.1, hy.2.1⟩⟩

/-- If the supplied Leray–Hopf path has essentially bounded enstrophy
before a finite time, some full restart there issues an exact-data mild
window reaching strictly past that time. -/
theorem exists_mild_window_crossing_of_bounded_enstrophy
    {ν s τ K : ℝ} {a : SpatialL2} {u : Velocity} {G : WeakGradient}
    (hν : 0 < ν) (hu : LerayHopf ν a u G) (hs : 0 ≤ s) (hτ : s < τ)
    (hD : ∀ᵐ r ∂volume.restrict (Ioo s τ), gradientEnergy (G r) ≤ K) :
    ∃ r ∈ Ioo s τ, EnergyStart ν u G r ∧
      LerayHopf ν (u r) (QFA.Endpoints.Restart.timeTranslate r u)
        (QFA.Endpoints.Restart.timeTranslate r G) ∧
      ∃ (d : PhysicalH1Sigma) (w : H1MildWindow hν d),
        d.val 0 = u r ∧ (∀ j : Fin 3, d.val j.succ = G r j) ∧ τ < r + w.duration := by
  let M := Real.sqrt (velocityEnergy a + K)
  obtain ⟨T, hT, B, _, common⟩ := bounded_h1_data_common_window hν (Real.sqrt_nonneg _ :
    0 ≤ M)
  let b := max s (τ - T)
  have hb : b < τ := max_lt hτ (sub_lt_self _ hT)
  have inside : Ioo b τ ⊆ Ioo s τ := Ioo_subset_Ioo (le_max_left _ _) le_rfl
  have positive : Ioo b τ ⊆ Ioo (0 : ℝ) τ := Ioo_subset_Ioo (hs.trans (le_max_left _ _)) le_rfl
  have mass : volume (Ioo b τ) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hb)).ne'
  obtain ⟨r, hr, ⟨hsol, hgrad, start, shifted⟩, hrD⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae mass
      ((ae_restrict_of_ae_restrict_of_subset positive (hu.ae_full_restart (hs.trans_lt hτ))).and
        (ae_restrict_of_ae_restrict_of_subset inside hD))
  let d := physicalH1SigmaOfWeakGradient (u r) (G r) hgrad hsol
  have hrE := hu.velocity_energy_le_initial hν.le (positive hr).1.le
  have hnorm : ‖d‖ ≤ M := by
    apply Real.le_sqrt_of_sq_le
    rw [physicalH1Sigma_norm_sq]
    exact add_le_add hrE hrD
  obtain ⟨w, hw⟩ := (common d hnorm).window
  refine ⟨r, inside hr, start, shifted, d, w, rfl, fun _ => rfl, ?_⟩
  rw [hw]
  have hrT : τ - T < r := (le_max_right s (τ - T)).trans_lt hr.1
  linarith

end AttackOnStokes.QFAEquivalence3
