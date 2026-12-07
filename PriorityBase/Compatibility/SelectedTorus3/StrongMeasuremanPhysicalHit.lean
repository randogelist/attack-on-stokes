import StrongMeasuremanPhysicalGraph
import StrongMeasuremanAtlas

/-! The homogeneous graph's middle coefficient path and quadratic term on a
closed prefix of an initial classical front. The product and heat operators
are the registered three-dimensional finite-window operators. -/

namespace StrongMeasureman.PhysicalHit

open AttackOnStokes AttackOnStokes.Bridges SingularClosure
open MethbokeAddon.WeakFouriermanB MeasureTheory Set

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1200000

abbrev M := PhysicalChart.M

variable {ν S T : ℝ} {a : Field} {u : SingularClosure.Velocity} {p : Pressure}

private theorem eq_of_coefficients {s : ℝ} {x y : FluxChart.H M}
    (h : ∀ k : FourierTrace.Lattice 3, FourierTrace.coefficients M s x k =
      FourierTrace.coefficients M s y k) : x = y := by
  apply Subtype.ext
  apply Lp.ext
  apply Measure.ae_count_iff.mpr
  intro k
  rw [← FluxNorm.weighted_raw M s x k, ← FluxNorm.weighted_raw M s y k]
  exact congrArg (fun z : FourierTrace.Velocity 3 => M.m k ^ (s/2) • z) (h k)

/-- The graph's order-one input is the physical order-one chart as soon as the
order-one-half trace of the Stokes representative reads the original velocity. -/
theorem mid_eq_of_readout (hT : 0 < T) (hν : 0 < ν) (H : InitialClassicalFront ν S a u p)
    (hTS : T < S) (x : GraphData.Data M T)
    (hread : ∀ t ∈ Icc 0 T, ∀ (k : FourierTrace.Lattice 3) (i : Fin 3),
      FourierTrace.coefficients M (1/2)
        (StokesEvaluation.trace (FourierTrace.scale M) hT (GraphData.solve M false hT hν x) t) k i =
        datumFourierCoeff (u t) k.val i) :
    GraphData.mid M (b := false) (hT := hT) (hν := hν) x =ᵐ[volume.restrict (Icc 0 T)]
      PhysicalEvolution.frontChart H := by
  let z := GraphData.solve M false hT hν x
  filter_upwards [StokesEvaluation.trace_ae (FourierTrace.scale M) hT z,
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t hp ht
  have htS : t ∈ Ico 0 S := ⟨ht.1,ht.2.trans_lt hTS⟩
  let hs := initial_front_smooth_slices ν S a u p H t htS
  rw [PhysicalEvolution.frontChart, dif_pos htS]
  apply eq_of_coefficients (s := 1)
  intro k
  have hmid := Measure.ae_count_iff.mp
    (SpectralInterpolation.read_middle M (1/2) (z.val.2.1 t)) k
  have hlow := Measure.ae_count_iff.mp
    (FourierTrace.adjacent_coefficients M (1/2) (z.val.2.1 t)) k
  norm_num only at hmid hlow
  ext i
  have hv := hread t ht k i
  change StokesEvaluation.trace (FourierTrace.scale M) hT z t = StokesSpectrum.J M (z.val.2.1 t) at hp
  rw [hp, hlow, ← hmid] at hv
  have hchart := PhysicalChart.raw_chart (u t) hs k.val i
  rw [SpatialFlux.Periodic.raw_sub] at hchart
  change FourierTrace.coefficients M (SpatialFlux.alpha 1) (PhysicalChart.chart (u t) hs) k i = _ at hchart
  rw [show SpatialFlux.alpha 1 = 1 by norm_num [SpatialFlux.alpha]] at hchart
  exact hv.trans hchart.symm

private theorem prefix_force_eq (hT : 0 < T) (H : InitialClassicalFront ν S a u p)
    (hTS : T < S) (t : ℝ) (ht : t ∈ Icc 0 T) :
    PhysicalForce.prefixForce H hT.le hTS t = -(SpatialFlux.Periodic.B 1 true
      (PhysicalEvolution.frontChart H t) (PhysicalEvolution.frontChart H t)) := by
  apply eq_of_coefficients (s := SpatialFlux.target 1)
  intro k
  ext i
  rw [PhysicalForce.coefficients_prefixForce _ _ _ _ ht,
    PhysicalEvolution.coefficients_neg_B]
  have hr : t ∈ Ico 0 S := ⟨ht.1,ht.2.trans_lt hTS⟩
  simp only [PhysicalEvolution.frontChart, dif_pos hr, PhysicalEvolution.signedCoeff_chart,
    PhysicalEvolution.physicalCoeff]

private theorem diagonal (q : FluxChart.H M) :
    CriticalDuhamel.Periodic.convection 1 true q q = SpatialFlux.Periodic.B 1 true q q := by
  change (1/2 : ℝ) • (SpatialFlux.Periodic.B 1 true q q + SpatialFlux.Periodic.B 1 true q q) = _
  rw [← two_smul ℝ, smul_smul]
  norm_num

private abbrev nonlinear {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) :=
  NormalizedResponse.force M (CriticalDuhamel.Periodic.embedding 1 true hT hν)
    (by unfold CriticalDuhamel.Periodic.constant; positivity) (CriticalDuhamel.Periodic.convection 1 true)

private theorem nonlinear_eq (hT : 0 < T) (hν : 0 < ν) (H : InitialClassicalFront ν S a u p)
    (hTS : T < S) (x : GraphData.Data M T)
    (hmid : GraphData.mid M (b := false) (hT := hT) (hν := hν) x =ᵐ[volume.restrict (Icc 0 T)]
      PhysicalEvolution.frontChart H) :
    nonlinear hT hν x x = -((PhysicalForce.prefixForce_memLp H hT.le hTS).toLp
      (PhysicalForce.prefixForce H hT.le hTS)) := by
  let f := PhysicalForce.prefixForce H hT.le hTS
  let hf := PhysicalForce.prefixForce_memLp H hT.le hTS
  let B := CriticalDuhamel.Periodic.convection 1 true
  apply Lp.ext
  filter_upwards [NormalizedResponse.force_ae M (CriticalDuhamel.Periodic.embedding 1 true hT hν)
    (by unfold CriticalDuhamel.Periodic.constant; positivity) B x x, hmid,
    Lp.coeFn_neg (hf.toLp f), hf.coeFn_toLp, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc]
    with t hr hm hneg hval ht
  let q := PhysicalEvolution.frontChart H t
  have hd : SpatialFlux.Periodic.B 1 true q q = -(f t) := by
    have he := congrArg Neg.neg (prefix_force_eq hT H hTS t ht)
    simpa only [neg_neg] using he.symm
  have hq : B q q = -(f t) := (diagonal q).trans hd
  exact hr.trans ((congrArg (fun z : FluxChart.H M => B z z) hm).trans
    (hq.trans ((congrArg Neg.neg hval).symm.trans hneg.symm)))

private theorem calibrated_hit {A X F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C : X ≃L[ℝ] A × F) (N : X →L[ℝ] X →L[ℝ] F) (x : X) (v : A) (f : F)
    (hx : C x = (v,f)) (hn : N x x = -f) :
    x - M4_2.signedDuhamel C N x x = C.symm (v,0) := by
  apply C.injective
  rw [map_sub, M4_2.signedDuhamel_forcing, C.apply_symm_apply, hx, hn, neg_neg]
  simp

/-- Cancel the signed quadratic force in the actual Stokes coordinates,
including the square-root-of-viscosity normalization of the second coordinate. -/
theorem hit_of_mid (hT : 0 < T) (hν : 0 < ν) (H : InitialClassicalFront ν S a u p)
    (hTS : T < S) (ha : SmoothSigmaZero a)
    {x : GraphData.Data M T}
    (hx : x = PhysicalData.windowData hν a ha (PhysicalForce.prefixForce H hT.le hTS)
      (PhysicalForce.prefixForce_memLp H hT.le hTS))
    (hmid : GraphData.mid M (b := false) (hT := hT) (hν := hν) x =ᵐ[volume.restrict (Icc 0 T)]
      PhysicalEvolution.frontChart H) :
    x - Periodic.product hT hν x x = Periodic.heat (T:=T) hν (PhysicalData.initial a ha) := by
  let f := PhysicalForce.prefixForce H hT.le hTS
  let hf := PhysicalForce.prefixForce_memLp H hT.le hTS
  let C := ResponseCoordinates.coordinates (T := T) M hν
  have coord : C x = (PhysicalData.initial a ha, hf.toLp f) := by
    rw [hx]
    change (PhysicalData.initial a ha, Real.sqrt ν • ((Real.sqrt ν)⁻¹ • hf.toLp f)) = _
    rw [smul_inv_smul₀ (Real.sqrt_pos.mpr hν).ne']
  exact calibrated_hit C (nonlinear hT hν) x (PhysicalData.initial a ha) (hf.toLp f)
    coord (nonlinear_eq hT hν H hTS x hmid)

/-- On every closed prefix of a supplied classical front the graph middle path
recovers the order-one chart of that physical velocity. -/
theorem prefix_mid (hT : 0 < T) (hν : 0 < ν) (H : InitialClassicalFront ν S a u p)
    (hTS : T < S) (ha : SmoothSigmaZero a) :
    GraphData.mid M (b := false) (hT := hT) (hν := hν)
      (PhysicalData.windowData hν a ha (PhysicalForce.prefixForce H hT.le hTS)
        (PhysicalForce.prefixForce_memLp H hT.le hTS)) =ᵐ[volume.restrict (Icc 0 T)]
      PhysicalEvolution.frontChart H :=
  mid_eq_of_readout hT hν H hTS _ (PhysicalGraph.prefix_trace hT hν H hTS ha)

/-- The periodic graph maps the actual finite-window physical data to the heat
embedding of the original datum, with no amplitude or chart-admission premise. -/
theorem prefix_hit (hT : 0 < T) (hν : 0 < ν) (H : InitialClassicalFront ν S a u p)
    (hTS : T < S) (ha : SmoothSigmaZero a) :
    let x := PhysicalData.windowData hν a ha (PhysicalForce.prefixForce H hT.le hTS)
      (PhysicalForce.prefixForce_memLp H hT.le hTS)
    x - Periodic.product hT hν x x = Periodic.heat (T:=T) hν (PhysicalData.initial a ha) :=
  hit_of_mid hT hν H hTS ha rfl (prefix_mid hT hν H hTS ha)

set_option maxHeartbeats 260000

/-- The coherent data restricted from the single half-line physical orbit satisfy
the registered signed equation on every positive finite horizon. -/
theorem orbit_hit (hT : 0 < T) (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p) :
    let x := PhysicalData.orbitData hν H T
    x - Periodic.product hT hν x x = Periodic.heat (T:=T) hν (PhysicalData.initial a (PhysicalData.smooth_initial H)) := by
  let f (z : Periodic.Window T) := z - Periodic.product hT hν z z
  exact (congrArg f (PhysicalData.prefixData_eq_orbitData hν H hT).symm).trans
    (prefix_hit hT hν (global_front H (T + 1)) (lt_add_one T) (PhysicalData.smooth_initial H))

/-- A zero-correction M7 representative for the actual orbit under the
supplied finite-window smooth predicates. Selection of this chart in an
independently specified subfamily is an additional condition. -/
theorem orbit_reference (hT : 0 < T) (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p)
    (smoothData : StokesSpectrum.H M → Prop) (smoothRef : Periodic.Window T → Prop)
    (hd : smoothData (PhysicalData.initial a (PhysicalData.smooth_initial H)))
    (hr : smoothRef (PhysicalData.orbitData hν H T)) :
    ∃ w : GGHRegularRepresentative (Periodic.product hT hν) (Periodic.heat hν) Periodic.trace smoothData smoothRef,
      w.chart.reference = PhysicalData.orbitData hν H T ∧ w.correction = 0 ∧
        w.readout = PhysicalData.initial a (PhysicalData.smooth_initial H) :=
  Periodic.representative_of_smooth_hit hT hν _ _ _ _ hr hd (orbit_hit hT hν H)

#print axioms orbit_hit
#print axioms orbit_reference
#print axioms prefix_hit
#print axioms mid_eq_of_readout
#print axioms hit_of_mid
end
end StrongMeasureman.PhysicalHit
