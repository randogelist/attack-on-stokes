import SingularClosure.CriticalClassicalWeakMomentum
import QuasiFeffermanB.SpatialAdmission

open Filter MeasureTheory Set SingularClosure QuasiFeffermanB
open scoped ContDiff Topology

namespace StrongMeasureman.AllDimensions

/-- An unforced smooth periodic solution preserves the zero mean of its initial velocity. -/
theorem periodic_velocity_mean_zero (ν : ℝ) (u : Velocity) (p : Pressure)
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × Vec => u z.1 z.2) forwardSpacetime)
    (hp : ContDiffOn ℝ ∞ (fun z : ℝ × Vec => p z.1 z.2) forwardSpacetime)
    (huper : ∀ t : ℝ, 0 ≤ t → SpatialPeriodic (u t))
    (hpper : ∀ t : ℝ, 0 ≤ t → SpatialPeriodic (p t))
    (hdiv : ∀ t : ℝ, 0 ≤ t → ∀ x : Vec, divergence (u t) x = 0)
    (heq : ∀ t : ℝ, 0 ≤ t → ∀ x : Vec,
      timeDerivative u t x + convection (u t) x + SingularClosure.gradient (p t) x =
        ν • laplacian (u t) x)
    (hzero : MeanZero (u 0)) (t : ℝ) (ht : 0 ≤ t) : MeanZero (u t) := by
  rcases ht.eq_or_lt with rfl | ht
  · exact hzero
  have htest : CriticalPositiveSolenoidalTest u :=
    ⟨hu.mono (fun z hz => (show 0 < z.1 from hz).le), fun r hr => huper r hr.le, fun r hr => hdiv r hr.le⟩
  have hps (r : ℝ) (hr : 0 < r) : ContDiff ℝ ∞ (p r) := by
    rw [← contDiffOn_univ]
    exact hp.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => hr.le)
  have hm := CRITICAL_CLASSICAL_NSE_INTEGRATED_WEAK_MOMENTUM ν u p htest hps
    (fun r hr => hpper r hr.le) (fun r hr => heq r hr.le)
  have hut : IntegrableOn (u t) unitCube volume :=
    (htest.spatial_smooth ht).continuous.continuousOn.integrableOn_compact isCompact_unitCube
  refine ⟨hut, ?_⟩
  ext i
  let c := unitVector i
  let f (r : ℝ) := physicalFieldInner (u r) (fun _ => c)
  -- Constant spatial tests make the integrated momentum independent of positive time.
  have hequal (r s : ℝ) (hr : 0 < r) (hs : 0 < s) : f r = f s := by
    have hordered (r s : ℝ) (hr : 0 < r) (hrs : r ≤ s) : f r = f s := by
      have h := hm.momentum (fun _ _ => c) (constant_positive_solenoidal_test c) r s hr hrs
      simp only [constant_weak_momentum_integrand, intervalIntegral.integral_zero] at h
      exact (sub_eq_zero.mp h).symm
    rcases le_total r s with h | h
    · exact hordered r s hr h
    · exact (hordered s r hs h).symm
  -- Extend by the time-zero value to take the limit from positive times on the cube.
  have hcu : Continuous (fun z : ℝ × Vec => u (max z.1 0) z.2) :=
    hu.continuousOn.comp_continuous ((continuous_fst.max continuous_const).prodMk continuous_snd)
      (fun z => show 0 ≤ max z.1 0 from le_max_right _ _)
  have hc : Continuous (fun r : ℝ => f (max r 0)) :=
    continuous_parametric_integral_of_continuous (f := fun r x => inner ℝ (u (max r 0) x) c)
      (hcu.inner continuous_const) isCompact_unitCube
  have hleft : Tendsto (fun r : ℝ => f (max r 0)) (𝓝[>] 0) (𝓝 (f 0)) := by
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hconst : Tendsto (fun r : ℝ => f (max r 0)) (𝓝[>] 0) (𝓝 (f t)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [max_eq_left (le_of_lt hr)]
    exact hequal t r ht hr
  have hsame := tendsto_nhds_unique hconst hleft
  change physicalFieldInner (u t) (fun _ => unitVector i) =
    physicalFieldInner (u 0) (fun _ => unitVector i) at hsame
  rw [physical_constant_pairing_coordinate, physical_constant_pairing_coordinate] at hsame
  have htcoord := (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integral_comp_comm hut
  have h0coord := (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integral_comp_comm hzero.1
  change spatialMean (u t) i = 0
  calc
    _ = ∫ x in unitCube, u t x i := htcoord.symm
    _ = ∫ x in unitCube, u 0 x i := hsame
    _ = spatialMean (u 0) i := h0coord
    _ = 0 := by rw [hzero.2]; rfl

end StrongMeasureman.AllDimensions
