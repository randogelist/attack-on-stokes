import StrongMeasuremanPhysicalData
import StrongMeasuremanPhysicalEvolution
import Spine.Bridges.StokesDuhamel

/-! # Physical coefficients of the continuous native Stokes velocity

The counting-measure Fourier readout commutes with the Hilbert-valued heat
convolution, including at the endpoints of every positive finite window.
-/

namespace StrongMeasureman.PhysicalGraph
open AttackOnStokes.Bridges SingularClosure MethbokeAddon.WeakFouriermanB
open Set MeasureTheory Filter
open scoped ENNReal Interval Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
abbrev M := PhysicalChart.M
abbrev K := FourierTrace.Lattice 3
abbrev V := StokesSpectrum.H M

/-- Bounded real-linear evaluation of a force coordinate at a single mode. -/
private def read (k : K) (i : Fin 3) : V →L[ℝ] ℂ :=
  let L : V →L[ℝ] ℂ := {
    toFun x := x.val k i
    map_add' x y := congrFun (congrArg WithLp.ofLp (Measure.ae_count_iff.mp
      (Lp.coeFn_add x.val y.val) k)) i
    map_smul' c x := congrFun (congrArg WithLp.ofLp (Measure.ae_count_iff.mp
      (Lp.coeFn_smul c x.val) k)) i
    cont := (PiLp.continuous_apply 2 _ i).comp
      ((PhysicalForce.continuous_eval k).comp continuous_subtype_val) }
  (M.m k ^ (-(SpatialFlux.target 1) / 2)) • L

private theorem read_apply (k : K) (i : Fin 3) (x : V) :
    read k i x = FourierTrace.coefficients M (SpatialFlux.target 1) x k i := rfl

private theorem read_lower (k : K) (i : Fin 3) (x : V) :
    read k i (StokesSpectrum.J M x) = FourierTrace.coefficients M (1 / 2) x k i := by
  have he := Measure.ae_count_iff.mp (FourierTrace.multiplier_ae M (FourierTrace.lower M) x) k
  have hp := zero_lt_one.trans_le (M.one_le k)
  have scalar : M.m k ^ (-(SpatialFlux.target 1) / 2) * (Real.sqrt (M.m k))⁻¹ =
      M.m k ^ (-((1 : ℝ) / 2) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hp.le, ← Real.rpow_add hp]
    norm_num [SpatialFlux.target]
  rw [read_apply, FourierTrace.coefficients, FourierTrace.coefficients, he, smul_smul]
  exact congrArg (fun c : ℝ => (c • x.val k) i) scalar

private theorem read_heat {ν τ : ℝ} (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (k : K) (i : Fin 3) (x : V) :
    read k i (StokesHeat.heat M false (ν * τ) x) =
      Real.exp (-(ν * FourierTrace.latticeEigen k) * τ) • read k i x := by
  have he := Measure.ae_count_iff.mp (StokesHeat.physical M (b := false) (mul_nonneg hν hτ) x) k
  have wave : StokesSpectrum.wave M false k = FourierTrace.latticeEigen k := by
    change 0 + FourierTrace.latticeEigen k - 0 = _
    ring
  have e : -(ν * τ) * StokesSpectrum.wave M false k = -(ν * FourierTrace.latticeEigen k) * τ := by
    rw [wave]
    ring
  rw [read_apply, read_apply, FourierTrace.coefficients, FourierTrace.coefficients, he, e, smul_comm]
  rfl

private theorem heat_continuous : Continuous (fun z : ℝ × V => StokesHeat.heat M false z.1 z.2) := by
  apply continuous_prod_of_continuous_lipschitzWith' _ 1
  · intro t
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul] using
      StokesHeat.contract M false t (x-y)
  · exact StokesDuhamel.strongly_continuous M false

private theorem kernel_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → E →L[ℝ] E) (hc : Continuous (fun z : ℝ × E => A z.1 z.2))
    (bound : ∀ s y, ‖A s y‖ ≤ ‖y‖) {T t ν : ℝ} (ht : t ∈ Icc 0 T)
    (f : Lp E 2 (volume.restrict (Icc 0 T))) :
    IntervalIntegrable (fun r : ℝ => A (ν * (t-r)) (f r)) volume 0 t := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
  have hf : MemLp (fun r => f r) 2 (volume.restrict (Icc 0 t)) :=
    (Lp.memLp f).mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right ht.2))
  have hs : Continuous (fun r : ℝ => ν * (t-r)) := continuous_const.mul (continuous_const.sub continuous_id)
  exact (hf.integrable (by norm_num)).norm.mono'
    (hc.comp_aestronglyMeasurable (hs.aestronglyMeasurable.prodMk hf.1))
    (.of_forall fun r => bound _ (f r))

/-- Physical variation of constants for the actual continuous graph velocity
at every time and every retained lattice mode, for arbitrary graph forcing. -/
theorem graph_duhamel {ν T t : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (x : StokesGraph.trajectories (StokesSpectrum.J M) T) (ht : t ∈ Icc 0 T) (k : K) (i : Fin 3) :
    FourierTrace.coefficients M (1 / 2) (StokesEvaluation.trace (FourierTrace.scale M) hT x t) k i =
      Real.exp (-(ν * FourierTrace.latticeEigen k) * t) • FourierTrace.coefficients M (1 / 2) x.val.1 k i +
      ∫ r in 0..t, Real.exp (-(ν * FourierTrace.latticeEigen k) * (t-r)) •
        FourierTrace.coefficients M (SpatialFlux.target 1) ((StokesSpectrum.graphEquiv M false hT hν x).2 r) k i := by
  let f := (StokesSpectrum.graphEquiv M false hT hν x).2
  let a := x.val.1
  let v := StokesEvaluation.trace (FourierTrace.scale M) hT x t
  let θ := Real.exp (-(ν * FourierTrace.latticeEigen k) * t)
  let A := StokesHeat.heat M false (ν*t) (StokesSpectrum.J M a)
  let F := fun r : ℝ => StokesHeat.heat M false (ν*(t-r)) (f r)
  have he : read k i (StokesSpectrum.J M v) = read k i (A + ∫ r in 0..t, F r) :=
    congrArg (read k i) (StokesDuhamel.native M false hT hν x ht)
  have hs : read k i A = θ • FourierTrace.coefficients M (1 / 2) a k i :=
    (read_heat hν.le ht.1 k i (StokesSpectrum.J M a)).trans
      (congrArg (fun z : ℂ => θ • z) (read_lower k i a))
  have hi : IntervalIntegrable F volume 0 t :=
    kernel_integrable (StokesHeat.heat M false) heat_continuous (StokesHeat.contract M false) ht f
  have change_integrand : (∫ r in 0..t, read k i (F r)) =
      ∫ r in 0..t, Real.exp (-(ν * FourierTrace.latticeEigen k) * (t-r)) •
        FourierTrace.coefficients M (SpatialFlux.target 1) (f r) k i := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht.1]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
    exact read_heat hν.le (sub_nonneg.mpr hr.2) k i (f r)
  exact (read_lower k i v).symm.trans <| he.trans <| ((read k i).map_add A _).trans <|
    congrArg₂ (fun z q : ℂ => z + q) hs (((read k i).intervalIntegral_comp_comm hi).symm.trans change_integrand)

variable {ν S T : ℝ} {a : Field} {u : Velocity} {p : Pressure}

private theorem window_trace (hT : 0 < T) (hν : 0 < ν)
    (H : InitialClassicalFront ν S a u p) (hTS : T < S) (ha : SmoothSigmaZero a)
    (g : ℝ → V) (hg : MemLp g 2 (volume.restrict (Icc 0 T)))
    (law : ∀ t ∈ Icc 0 T, ∀ k : K, ∀ i : Fin 3,
      FourierTrace.coefficients M (SpatialFlux.target 1) (g t) k i = PhysicalEvolution.physicalCoeff (u t) k i)
    (t : ℝ) (ht : t ∈ Icc 0 T) (k : K) (i : Fin 3) :
    FourierTrace.coefficients M (1 / 2) (StokesEvaluation.trace (FourierTrace.scale M) hT
      (GraphData.solve M false hT hν (PhysicalData.windowData hν a ha g hg)) t) k i =
        datumFourierCoeff (u t) k.val i := by
  let x := GraphData.solve M false hT hν (PhysicalData.windowData hν a ha g hg)
  let f := (StokesSpectrum.graphEquiv M false hT hν x).2
  have pair_eq := PhysicalData.stokes_readout hT hν a ha g hg
  have aeq : x.val.1 = PhysicalData.initial a ha :=
    (congrArg Prod.fst (StokesSpectrum.graphEquiv_apply M false hT hν x)).symm.trans
      (congrArg (fun z : V × StokesSpectrum.F M T => z.1) pair_eq)
  have feq : f = hg.toLp g := congrArg (fun z : V × StokesSpectrum.F M T => z.2) pair_eq
  have acoeff : FourierTrace.coefficients M (1 / 2) x.val.1 k i = datumFourierCoeff a k.val i :=
    (congrArg (fun z : V => FourierTrace.coefficients M (1 / 2) z k i) aeq).trans
      (congrArg (fun z : FourierTrace.Velocity 3 => z i) (PhysicalData.initial_coefficients a ha k))
  have sub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have ac : (fun r => FourierTrace.coefficients M (SpatialFlux.target 1) (f r) k i)
      =ᵐ[volume.restrict (Ioc 0 t)] fun r => PhysicalEvolution.physicalCoeff (u r) k i := by
    have hh := hg.coeFn_toLp.filter_mono (ae_mono (Measure.restrict_mono_set _ sub))
    filter_upwards [hh, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr hs
    exact (congrArg (fun z : V => FourierTrace.coefficients M (SpatialFlux.target 1) z k i)
      ((congrArg (fun v : StokesSpectrum.F M T => v r) feq).trans hr)).trans (law r (sub hs) k i)
  have physical := PhysicalEvolution.duhamel_of_ae_coeff H t ⟨ht.1,ht.2.trans_lt hTS⟩ k i _ ac
  exact (graph_duhamel hT hν x ht k i).trans <|
    (congrArg (fun z : ℂ => Real.exp (-(ν * FourierTrace.latticeEigen k) * t) • z +
        ∫ r in 0..t, Real.exp (-(ν * FourierTrace.latticeEigen k) * (t-r)) •
          FourierTrace.coefficients M (SpatialFlux.target 1) (f r) k i) acoeff).trans physical.symm

/-- On every closed prefix of the smooth front, the continuous graph velocity
has the original physical Fourier coefficients at every time. -/
theorem prefix_trace (hT : 0 < T) (hν : 0 < ν) (H : InitialClassicalFront ν S a u p)
    (hTS : T < S) (ha : SmoothSigmaZero a) (t : ℝ) (ht : t ∈ Icc 0 T) (k : K) (i : Fin 3) :
    FourierTrace.coefficients M (1 / 2) (StokesEvaluation.trace (FourierTrace.scale M) hT
      (GraphData.solve M false hT hν (PhysicalData.windowData hν a ha (PhysicalForce.prefixForce H hT.le hTS)
        (PhysicalForce.prefixForce_memLp H hT.le hTS))) t) k i = datumFourierCoeff (u t) k.val i :=
  window_trace hT hν H hTS ha _ _ (PhysicalForce.coefficients_prefixForce H hT.le hTS) t ht k i

/-- The window of the global physical orbit has the same untruncated readout. -/
theorem orbit_trace (hT : 0 < T) (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p)
    (t : ℝ) (ht : t ∈ Icc 0 T) (k : K) (i : Fin 3) :
    FourierTrace.coefficients M (1 / 2) (StokesEvaluation.trace (FourierTrace.scale M) hT
      (GraphData.solve M false hT hν (PhysicalData.orbitData hν H T)) t) k i =
        datumFourierCoeff (u t) k.val i :=
  window_trace hT hν (global_front H (T+1)) (lt_add_one T) (PhysicalData.smooth_initial H)
    (PhysicalForce.force H) (PhysicalData.orbitForce_memLp hν H T)
    (fun r hr => PhysicalForce.coefficients_force H r hr.1) t ht k i

#print axioms prefix_trace
#print axioms orbit_trace

#print axioms graph_duhamel
end
end StrongMeasureman.PhysicalGraph
