import QFASafeH1Restart.DuhamelContinuity

/-! Local physical Navier–Stokes evolution on ℝ³ from the original H¹ datum. -/
namespace AttackOnStokes.QFAEquivalence3

open Set MethbokeAddon.QuasiFeffermanA

/-- A mild solution on a positive time interval, with the original velocity
and weak gradient at zero and uniqueness in the stated path ball. -/
structure H1MildWindow {ν : ℝ} (hν : 0 < ν) (d : PhysicalH1Sigma) where
  duration : ℝ
  duration_pos : 0 < duration
  path : PhysicalRestartPath duration
  initial : path.val.1 ⟨0, le_rfl, duration_pos.le⟩ = d
  mild : path = freeHeatRestartPath hν duration d - restartDuhamelPath hν path
  unique_in_ball : ∃ B : ℝ, ‖path‖ ≤ B ∧ ∀ y : PhysicalRestartPath duration, ‖y‖ ≤ B →
    y = freeHeatRestartPath hν duration d - restartDuhamelPath hν y → y = path

/-- Evaluation of the fixed-point equation at elapsed time zero recovers the
full H¹ graph datum. -/
theorem h1_mild_initial {ν T : ℝ} {hν : 0 < ν} (hT : 0 < T)
    {d : PhysicalH1Sigma} {x : PhysicalRestartPath T}
    (hm : x = freeHeatRestartPath hν T d - restartDuhamelPath hν x) :
    x.val.1 ⟨0, le_rfl, hT.le⟩ = d := by
  let z : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  have h := congrArg (fun y : PhysicalRestartPath T => y.val.1 z) hm
  change x.val.1 z = (freeHeatRestartPath hν T d).val.1 z - restartDuhamel hν x 0 at h
  rw [freeHeatRestartPath_initial hν hT.le] at h
  simpa only [restartDuhamel, intervalIntegral.integral_same, sub_zero] using h

/-- Existence and uniqueness of the exact-data mild path in a specified ball
on the entire prescribed interval. -/
def UniqueH1MildOn {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) (d : PhysicalH1Sigma) (B : ℝ) : Prop :=
  ∃! x : PhysicalRestartPath T, ‖x‖ ≤ B ∧
    x = freeHeatRestartPath hν T d - restartDuhamelPath hν x ∧
    x.val.1 ⟨0, le_rfl, hT.le⟩ = d

theorem UniqueH1MildOn.window {ν T B : ℝ} {hν : 0 < ν} {hT : 0 < T} {d : PhysicalH1Sigma}
    (h : UniqueH1MildOn hν hT d B) : ∃ w : H1MildWindow hν d, w.duration = T := by
  obtain ⟨x, ⟨hx, hm, hi⟩, hu⟩ := h
  exact ⟨⟨T, hT, x, hi, hm, B, hx, fun y hy he =>
    hu y ⟨hy, he, h1_mild_initial (d := d) (x := y) (hν := hν) hT he⟩⟩, rfl⟩

/-- Every solenoidal H¹ datum on the whole space has an exact mild window at
each positive viscosity. -/
theorem qfa_h1_local {ν : ℝ} (hν : 0 < ν) (d : PhysicalH1Sigma) :
    Nonempty (H1MildWindow hν d) := by
  obtain ⟨T, B, hT, _, x, ⟨hB, hm⟩, hu⟩ := exists_unique_mild_restart_in_ball hν d
  exact ⟨⟨T, hT, x, h1_mild_initial hT hm, hm, B, hB, fun y hy he => hu y ⟨hy, he⟩⟩⟩

end AttackOnStokes.QFAEquivalence3
