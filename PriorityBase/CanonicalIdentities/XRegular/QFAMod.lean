import XRegular.QNSEDTraceComparison

/-! The QNSED junction for a regular torus slice and the physical restart of a
whole-space weak path from its localization, in dimension three. -/
namespace AttackOnStokes.QFAEquivalence3

open Filter MeasureTheory Set MethbokeAddon.QuasiFeffermanA
open scoped Interval Topology

/-- A positive mild interval at the calibrated native restart of this exact
weak path. The restart carries its original velocity, gradient and time shift. -/
structure NativeMildRestart {ν : ℝ} (hν : 0 < ν) (a : SpatialL2)
    (u : Velocity) (G : WeakGradient) where
  restart : SafeH1Restart restartParameter ν a u G
  before_cutoff : restart.time < PhysicalRoot.cutoff ν a
  duration : Ioi (0 : ℝ)
  path : PhysicalRestartPath duration.val
  initial : path.val.1 ⟨0, le_rfl, duration.property.le⟩ = restart.datum
  mild : ∀ t : Icc (0 : ℝ) duration.val, path.val.1 t =
    wholeSpaceHeatH1Sigma hν.le t.property.1 restart.datum -
      ∫ s in (0 : ℝ)..t.val, projectedWholeSpaceHeatKernel hν s
        (restartConvection path path (t.val - s))

/-- The nonzero native branch, for any supplied full-volume weak path. -/
theorem native_mild_restart {ν : ℝ} (hν : 0 < ν) {a : SpatialL2}
    (ha : a ≠ 0) {u : Velocity} {G : WeakGradient} (hu : LerayHopf ν a u G) :
    Nonempty (NativeMildRestart hν a u G) := by
  obtain ⟨r, hr⟩ := restart_before_physical_cutoff (ν := ν) (a := a) (u := u) (G := G) hν ha hu
  obtain ⟨T, x, hi, hm⟩ := r.exists_local_mild_future hν
  exact ⟨⟨r, hr, T, x, hi, hm⟩⟩

/-- QFB supplies a single representative of the given torus tail. For each
slice and ball, its localized mild window and every native weak path from the
localized datum share a strong initial trace. Nonzero data give a native mild
restart before the physical cutoff. Zero data have the full physical QFA
conclusion. In the smooth-solvability case, A/B supplies a global classical
solution on this same localized datum. -/
theorem QFA_mod {ν τ : ℝ} (hν : 0 < ν) {b : SingularClosure.CriticalPhysicalL2}
    (hb : QuasiFeffermanB.EnergySigmaZero b) {u G} (hu : SingularClosure.CriticalLerayHopf ν b u G)
    (hτ : QuasiFeffermanB.cutoff b ν < τ) :
    ∃ V P, QuasiFeffermanB.ClassicalTail ν τ V P ∧
      (∀ s ≥ τ, u s =ᵐ[volume.restrict SingularClosure.unitCube] V s) ∧
      ∀ s ≥ τ, ∀ R > (0 : ℝ), ∃ w : LocalizedMildWindow ν hν (V s) R,
        let a := w.datum.value.toLp 2 volume
        (∀ v H, LerayHopf ν a v H →
          Tendsto (fun t : ℝ => ‖v t - (restartWindowState w.path t).val 0‖) (𝓝[>] 0) (𝓝 0)) ∧
        ((a = 0 ∧ PhysicalRoot.DatumConclusion ν a) ∨
          (a ≠ 0 ∧ ∀ v H, LerayHopf ν a v H → Nonempty (NativeMildRestart hν a v H))) ∧
        ((MethbokeAddon.R3Ehrenfest.NSE_A ν ↔ MethbokeAddon.EhrenfestObstruction.NSE_B ν) →
          MethbokeAddon.EhrenfestObstruction.NSE_B ν →
          ∃ U p, PhysicalRoot.ClassicalTail ν 0 U p ∧ MethbokeAddon.R3Ehrenfest.UniformFiniteEnergy U ∧
            U 0 = w.datum.value ∧ EqOn (U 0) (V s) (Metric.closedBall 0 R)) := by
  obtain ⟨V, P, hc, hrep, windows⟩ := qfb_to_wholeSpace_mild hν hb hu hτ
  refine ⟨V, P, hc, hrep, ?_⟩
  intro s hs R hR
  obtain ⟨w⟩ := windows s hs R hR
  refine ⟨w, fun _ _ hv => w.weak_mild_error_tendsto hv, ?_, w.classical_of_AB⟩
  by_cases hz : w.datum.value.toLp 2 volume = 0
  · exact Or.inl ⟨hz, hz.symm ▸ ZeroDatum.datumConclusion_zero ν hν⟩
  · exact Or.inr ⟨hz, fun _ _ hv => native_mild_restart hν hz hv⟩

end AttackOnStokes.QFAEquivalence3
