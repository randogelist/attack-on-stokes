import XRegular.QFASmallDataWindow
import XRegular.QFANonzeroDatum
import MethbokeAddon.QuasiFeffermanA.PhysicalRoot

/-! A finite interval beyond the sharp physical QFA cutoff from the exact
whole-space H¹ datum, with no supplied trajectory. -/
namespace AttackOnStokes.QFAEquivalence3

open Set MethbokeAddon.QuasiFeffermanA

private theorem small_velocity_cutoff (ν : ℝ) : ∃ ρ > (0 : ℝ),
    ∀ a : SpatialL2, ‖a‖ < ρ → PhysicalRoot.cutoff ν a < 1 := by
  let f := fun r : ℝ => 8 * r ^ 4 / (27 * Real.pi ^ 4 * ν ^ 5)
  have hc : Continuous f := (continuous_const.mul (continuous_id.pow 4)).div_const _
  obtain ⟨ρ, hρ, near⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) 1 zero_lt_one
  refine ⟨ρ, hρ, ?_⟩
  intro a ha
  have hn : dist (f ‖a‖) (f 0) < 1 := near (x := ‖a‖)
    (by simpa only [dist_zero_right, Real.norm_of_nonneg (norm_nonneg a)] using ha)
  have hz : f 0 = 0 := by simp [f]
  rw [hz, Real.dist_eq, sub_zero] at hn
  exact (le_abs_self _).trans_lt hn

set_option maxHeartbeats 1600000 in
/-- For any prescribed positive length H, every datum in a positive H¹ ball
has a physical mild evolution from time zero extending more than H past its
own sharp QFA cutoff. One horizon and one uniqueness ball work for all
these data. The admissible data radius can depend on viscosity and H. -/
theorem QFA_finite_horizon {ν H : ℝ} (hν : 0 < ν) (hH : 0 < H) :
    ∃ ε > (0 : ℝ), ∃ B > (0 : ℝ), ∀ d : PhysicalH1Sigma, ‖d‖ < ε →
      PhysicalRoot.cutoff ν (d.val 0) + H < H + 1 ∧
      UniqueH1MildOn hν (add_pos hH zero_lt_one) d B := by
  obtain ⟨η, hη, B, hB, windows⟩ := small_data_mild_on_horizon (T := H + 1) hν (add_pos hH zero_lt_one)
  obtain ⟨ρ, hρ, cutoff_bound⟩ := small_velocity_cutoff ν
  refine ⟨min η ρ, lt_min hη hρ, B, hB, ?_⟩
  intro d hd
  have hnorm : ‖d.val 0‖ ≤ ‖d‖ := PiLp.norm_apply_le d.val 0
  have hcut := cutoff_bound (d.val 0) (hnorm.trans_lt (lt_min_iff.mp hd).2)
  exact ⟨by simpa only [add_comm] using add_lt_add_left hcut H, windows d (lt_min_iff.mp hd).1.le⟩

set_option maxHeartbeats 1600000 in
/-- In particular, at each prescribed horizon the ball above contains
nonzero original velocity data evolving for that long beyond their cutoff. -/
theorem exists_nonzero_qfa_finite_horizon {ν H : ℝ} (hν : 0 < ν) (hH : 0 < H) :
    ∃ (d : PhysicalH1Sigma) (w : H1MildWindow hν d), d.val 0 ≠ 0 ∧
      PhysicalRoot.cutoff ν (d.val 0) + H < w.duration := by
  obtain ⟨ε, hε, B, _, solve⟩ := QFA_finite_horizon hν hH
  obtain ⟨g, hg⟩ := exists_ne_zero_physicalH1Sigma
  let c := ε / (2 * (‖g‖ + 1))
  have hc : 0 < c := by dsimp [c]; positivity
  have hn : ‖c • g‖ < ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    calc
      _ < c * (‖g‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hc
      _ = ε / 2 := by dsimp [c]; field_simp [show ‖g‖ + 1 ≠ 0 by positivity]
      _ < ε := half_lt_self hε
  obtain ⟨hcut, solution⟩ := solve (c • g) hn
  obtain ⟨w, hw⟩ := solution.window
  refine ⟨c • g, w, ?_, hw.symm ▸ hcut⟩
  change c • g.val 0 ≠ 0
  exact smul_ne_zero hc.ne' hg

end AttackOnStokes.QFAEquivalence3
