import XRegular.QFAH1Window

/-! Approximate each Euclidean energy datum by positive nonlinear mild windows
issued from its solenoidal heat regularizations. -/
namespace AttackOnStokes.QFAEquivalence3

open Filter FourierTransform MeasureTheory Set MethbokeAddon.QuasiFeffermanA
open scoped FourierTransform Topology

/-- The velocity of the H¹ heat regularization of a solenoidal L² datum
converges strongly in full volume to the prescribed datum. -/
theorem qfa_energy_heat_trace {ν : ℝ} (hν : 0 < ν) (a : EnergyDatum) :
    Tendsto (fun s : ℝ => (projectedWholeSpaceHeatKernel hν s a.val).val 0)
      (𝓝[>] 0) (𝓝 a.val) := by
  let f := fun t : ℝ => realWholeSpaceHeat hν.le (le_max_right t 0) a.val
  have hc : Continuous f := by
    let T := Lp.fourierTransformₗᵢ Space QFA.Endpoints.Agmon.ComplexVector
    exact RealFourier.realPartL2CLM.continuous.comp (T.symm.continuous.comp
      (continuous_wholeSpaceHeatFourier hν.le (𝓕 (QFA.Endpoints.Representation.complexifyL2 a.val))))
  have h0 : f 0 = a.val := by simp only [f, max_self, realWholeSpaceHeat_zero]
  have hl := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [h0] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with s hs
  have hs' : 0 < s := hs
  simp only [f, max_eq_left hs'.le, projectedWholeSpaceHeatKernel_velocity hν hs',
    (LeraySolenoidal.realLeray_eq_self_iff_solenoidal a.val).mpr a.property]

set_option maxHeartbeats 1600000 in
/-- At every sufficiently small heat time, an actual nonlinear mild path
stays within the prescribed L² tolerance of the original energy datum
throughout a positive interval. Its elapsed duration can depend on the heat
time and the tolerance. -/
theorem qfa_energy_approximation {ν : ℝ} (hν : 0 < ν) (a : EnergyDatum)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∃ (w : H1MildWindow hν (projectedWholeSpaceHeatKernel hν s a.val)) (δ : ℝ),
        0 < δ ∧ δ ≤ min s w.duration ∧
        ∀ t : Icc (0 : ℝ) w.duration, t.val ≤ δ → dist ((w.path.val.1 t).val 0) a.val < ε := by
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    Metric.tendsto_nhds.mp (qfa_energy_heat_trace hν a) (ε / 2) (half_pos hε)] with s hs hclose
  obtain ⟨w⟩ := qfa_h1_local hν (projectedWholeSpaceHeatKernel hν s a.val)
  let z : Icc (0 : ℝ) w.duration := ⟨0, le_rfl, w.duration_pos.le⟩
  let v := fun t : Icc (0 : ℝ) w.duration => (w.path.val.1 t).val 0
  have hc : Continuous v :=
    physicalH1Velocity.continuous.comp (physicalH1SigmaToH1LI.continuous.comp w.path.val.1.continuous)
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := z)) (ε / 2) (half_pos hε)
  let δ := min (min s w.duration) (η / 2)
  refine ⟨w, δ, lt_min (lt_min hs w.duration_pos) (half_pos hη), min_le_left _ _, ?_⟩
  intro t ht
  have htz : dist t z < η := by
    change dist t.val (0 : ℝ) < η
    rw [Real.dist_eq, sub_zero, abs_of_nonneg t.property.1]
    exact (ht.trans (min_le_right _ _)).trans_lt (half_lt_self hη)
  have hi : v z = (projectedWholeSpaceHeatKernel hν s a.val).val 0 := by
    simp only [v, z, w.initial]
  calc
    dist (v t) a.val ≤ dist (v t) (v z) + dist (v z) a.val := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hball htz) (hi.symm ▸ hclose)
    _ = ε := add_halves ε

end AttackOnStokes.QFAEquivalence3
