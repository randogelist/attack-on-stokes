import Spine.Bridges.O4PeriodicClassicalReadout

/-! # O4: classical momentum of the actual admitted periodic trajectory

Use the native homogeneous solved slabs and the continuous full-lattice
Wiener moment curves already constructed in O4PeriodicClassicalReadout.
The signed spectral balance is proved in the same graph, with the
zero pressure mode fixed. The generic temporal and spatial synthesis
theorems then apply to arbitrary graph hits, not merely small data.

This is a candidate for the classical physical readout of an existing
admitted smooth datum. No universal nonlinear admission is asserted.
A full EnergyPath.Witness still requires the separate physical L²
representative, weak-test and energy calibration. Source preparation,
not a native compiler receipt or final certification.
-/
namespace AttackOnStokes.Bridges.O4PeriodicMomentum

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open O4PeriodicHalfLine O4PeriodicDataTower O4PeriodicClassicalReadout
open CriticalEndpoint CriticalVelocityIntegrability CriticalVelocityFamilies
open CriticalVelocityContinuity Mejor.Fourierman
open scoped ENNReal Interval Topology InnerProductSpace ContDiff BigOperators ComplexConjugate

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000

variable (q : ℕ)
local notation "G" => O4PeriodicHalfLine.model q
local notation "B" => SpatialFlux.Periodic.B q true
local notation "s" => ((q:ℝ)/2)
abbrev Modes := Lp (Velocity (q+2)) 1 (Measure.count : Measure (Freq q))

private theorem freq_sub (a b : Freq q) : freq q (a-b)=freq q a-freq q b := by
  ext i
  exact Int.cast_sub _ _

private theorem freq_neg (k : Freq q) : freq q (-k) = -freq q k := by
  ext i
  simp [freq,latticeFrequency]

private theorem wave_eq :
    (fun z : Freq q => fouriermanWave (freq q z).ofLp) = wave q :=
  funext fun z => CriticalPhysical.wave_eq (freq q z)

private theorem wave_norm (k : Freq q) :
    ‖wave q k‖=2*Real.pi*‖freq q k‖ := by
  rw [← wave_eq q]
  exact CriticalCanonicalRate.wave_norm _

private theorem wave_sub (a b : Freq q) :
    ‖wave q a‖ ≤ ‖wave q b‖+‖wave q (a-b)‖ := by
  rw [← wave_eq q]
  exact CriticalCanonicalRate.wave_sub (freq q) (freq_sub q) a b

private theorem wave_square (k : FourierTrace.Lattice (q+2)) :
    StokesSpectrum.wave G false k = ‖wave q k.val‖^2 := by
  change StokesSpectrum.wave G false k =
    ‖FluxEnergy.wave (fun i => (k.val i:ℝ))‖^2
  rw [FluxEnergy.square_wave]
  simp [StokesSpectrum.wave,StokesSpectrum.shift,O4PeriodicHalfLine.model,
    CriticalDuhamel.Periodic.model,FourierTrace.periodic,latticeEigen] <;> ring

/-- The full-lattice time derivative retains exactly the graph's
lower-order derivative coordinates, extended by a zero constant mode. -/
def rateModes {T : ℝ} (z : Slab G T) (t : ℝ) : Freq q → Velocity (q+2) :=
  zeroExtend (coefficients G (s-1) (z.val.2.2 t))

/-- Spectral unforced momentum of a native homogeneous nonlinear slab.
The pressure correction is the original unprojected tensor pressure,
not a new or independently chosen forcing. -/
theorem homogeneous_frequency_balance {ν T : ℝ} (hν : 0<ν) (hT : 0<T)
    (z : Slab G T) (sol : CriticalEndpoint.solves G false (-B) hT hν z) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      CriticalPhysical.FrequencyBalance Measure.count (wave q) ν
        (SpatialFlux.Periodic.raw q true (CriticalEndpoint.mid G z t)) (rateModes q z t) := by
  filter_upwards [(CriticalEndpoint.solves_iff G false (-B) hT hν z).mp sol]
    with t hs
  let b := CriticalEndpoint.mid G z t
  let f := SpatialFlux.Periodic.raw q true b
  have force : z.val.2.2 t + ν • D G false (z.val.2.1 t) = -B b b := hs
  have hin := (SpatialFlux.Periodic.input q true).mem b
  apply Measure.ae_count_iff.mpr
  intro k
  by_cases hk : k=0
  · subst k
    have h0 : wave q 0=0 := by
      ext i
      simp [wave,SpatialFlux.Periodic.k,FluxEnergy.wave]
    change rateModes q z t 0 + (ν*‖wave q 0‖^2) • f 0 +
      CriticalPressure.divergence Measure.count (wave q) f f 0 +
      CriticalPressure.gradient (wave q 0)
        (CriticalPressure.pressure (wave q 0)
          (CriticalPressure.divergence Measure.count (wave q) f f 0))=0
    simp [rateModes,zeroExtend,h0,CriticalPressure.divergence,CriticalPressure.gradient]
  · let l : FourierTrace.Lattice (q+2) := ⟨k,hk⟩
    have hα : s+1/2=SpatialFlux.alpha q := by unfold SpatialFlux.alpha; ring
    have htarget : s-1=SpatialFlux.target q := by rfl
    have hf : f k = coefficients G (SpatialFlux.alpha q) b l :=
      SpatialFlux.Periodic.raw_sub q true b l
    have hr := Measure.ae_count_iff.mp
      (CriticalPhysical.split_rate G false s ν z t) l
    change CriticalPressure.rate G false (s-1) ν z t l =
      coefficients G (s-1) (z.val.2.2 t) l +
        (ν*StokesSpectrum.wave G false l) • coefficients G (s+1/2) b l at hr
    rw [hα, wave_square q l, ← hf] at hr
    have hB := Measure.ae_count_iff.mp
      (SpatialFlux.Periodic.coefficients_B q true b b) l
    have hneg : coefficients G (s-1) (-B b b) l =
        -coefficients G (s-1) (B b b) l := by
      simpa only [Pi.smul_apply,neg_one_smul] using Measure.ae_count_iff.mp
        (FluxNorm.raw_smul G (s-1) (-1) (B b b)) l
    have hres : CriticalPressure.rate G false (s-1) ν z t l =
        -SpatialFlux.Periodic.output q true b b l := by
      unfold CriticalPressure.rate
      rw [force,hneg,htarget,hB]
    have hflux := CriticalPressure.flux_eq Measure.count hin hin (wave q) k
    change rateModes q z t k+(ν*‖wave q k‖^2) • f k+
      CriticalPressure.divergence Measure.count (wave q) f f k+
      CriticalPressure.gradient (wave q k)
        (CriticalPressure.pressure (wave q k)
          (CriticalPressure.divergence Measure.count (wave q) f f k))=0
    calc
      _ = CriticalPressure.rate G false (s-1) ν z t l +
          (CriticalPressure.divergence Measure.count (wave q) f f k+
            CriticalPressure.gradient (wave q k)
              (CriticalPressure.pressure (wave q k)
                (CriticalPressure.divergence Measure.count (wave q) f f k))) := by
        rw [rateModes,zeroExtend,dif_neg hk,hr]
        abel
      _ = _ := by
        rw [← hflux,hres]
        exact neg_add_cancel _

/-- On every positive slab, identify the continuous full-lattice rate
with the actual graph derivative. This invokes the existing temporal
readout in the homogeneous model. -/
theorem positive_time_readout {ν δ T : ℝ} (hν : 0<ν) (hd : 0<δ) (hlt : δ<T)
    (a : V q) (x : Coordinate q)
    (hit : criticalDuhamelGraph (O4PeriodicGraph.product q hν) x =
      O4PeriodicGraph.heat q a)
    (F R : ℝ → Modes q) (cr : ContinuousOn R (Icc δ T))
    (hf : ∀ t ∈ Icc δ T, ⇑(F t)=ᵐ[Measure.count] profile q hν x t)
    (hr : ∀ t ∈ Icc δ T, ⇑(R t)=ᵐ[Measure.count]
      fouriermanMomentumRate Measure.count (wave q) ν (F t)) :
    ∀ t ∈ Icc δ T, HasDerivWithinAt F (R t) (Icc δ T) t := by
  let hT := hd.trans hlt
  let z := GraphData.solve G false hT hν (restriction q T x)
  obtain ⟨_,sol,agree⟩ := GGH_PERIODIC_HIT_SOLVES_SLAB q hT hν a x hit
  apply CriticalPeriodicTime.full q true hT hν z sol hd hlt s F R cr
  · intro t ht
    have e := funext (Measure.ae_count_iff.mp (hf t ht))
    rw [e,profile,← agree (Icc_subset_Icc_left hd.le ht)]
  · have sub : Icc δ T ⊆ Icc (0:ℝ) T := Icc_subset_Icc_left hd.le
    have hmid := CriticalVelocityIntegrability.middle_trace (M:=G) s hT z
    filter_upwards [(homogeneous_frequency_balance q hν hT z sol).filter_mono
      (ae_mono (Measure.restrict_mono sub le_rfl)),hmid.filter_mono
        (ae_mono (Measure.restrict_mono sub le_rfl)),
      ae_restrict_mem measurableSet_Icc] with t hb hm ht
    let b := CriticalEndpoint.mid G z t
    let f := SpatialFlux.Periodic.raw q true b
    have eq : ⇑(F t)=ᵐ[Measure.count] f := by
      apply (hf t ht).trans
      apply Measure.ae_count_iff.mpr
      intro k
      by_cases hk : k=0
      · subst k
        simp [profile,zeroExtend,f,SpatialFlux.Periodic.raw_zero]
      · let l : FourierTrace.Lattice (q+2) := ⟨k,hk⟩
        have hα : s+1/2=SpatialFlux.alpha q := by unfold SpatialFlux.alpha; ring
        calc
          _ = coefficients G s (CriticalEndpoint.trace G hT z t) l := by
            rw [profile,zeroExtend,dif_neg hk,agree (sub ht)]
          _ = coefficients G (s+1/2) b l :=
            (Measure.ae_count_iff.mp hm l).symm
          _ = f k := by
            rw [hα]
            exact (SpatialFlux.Periodic.raw_sub q true b l).symm
    have hrate := CriticalPhysical.rate_of_balance Measure.count (wave q) f (rateModes q z t)
      ((SpatialFlux.Periodic.input q true).mem b) (F t) eq hb
    exact funext (Measure.ae_count_iff.mp ((hr t ht).trans hrate.symm))

/-- The positive-time strong Wiener evolution of the actual admitted
graph, constructed from its continuous all-order moment families. -/
theorem positive_evolution {ν δ T : ℝ} (hν : 0<ν) (hd : 0<δ) (hlt : δ<T)
    (a : V q) (x : Coordinate q)
    (hit : criticalDuhamelGraph (O4PeriodicGraph.product q hν) x =
      O4PeriodicGraph.heat q a) :
    CriticalCanonicalEvolution.Evolution Measure.count (wave q) ν δ T (profile q hν x) := by
  have state := CriticalCanonicalRate.of_families Measure.count (freq q)
    (fun k => fouriermanWave (freq q k).ofLp) (measurable_of_countable _)
    (fun k => CriticalCanonicalRate.wave_norm (freq q k)) _
    (positive_families q hν hd hlt a x hit)
  rw [wave_eq q] at state
  obtain ⟨U,cu,hu,hm⟩ := state
  obtain ⟨S,_,cs,hs⟩ := fourierman_weighted_momentum_rate Measure.count
    (wave q) (measurable_of_countable _) (wave_sub q) ν U cu hm 0
  let F (t : ℝ) : Modes q := if ht : t∈Icc δ T then U ⟨t,ht⟩ else 0
  let R (t : ℝ) : Modes q := if ht : t∈Icc δ T then S ⟨t,ht⟩ else 0
  have f_eq (t : ℝ) (ht : t∈Icc δ T) : F t=U ⟨t,ht⟩ := dif_pos ht
  have r_eq (t : ℝ) (ht : t∈Icc δ T) : R t=S ⟨t,ht⟩ := dif_pos ht
  have cf : ContinuousOn F (Icc δ T) :=
    continuousOn_iff_continuous_domRestrict.mpr (cu.congr fun t => (f_eq t t.property).symm)
  have cr : ContinuousOn R (Icc δ T) :=
    continuousOn_iff_continuous_domRestrict.mpr (cs.congr fun t => (r_eq t t.property).symm)
  have hf (t : ℝ) (ht : t∈Icc δ T) : ⇑(F t)=ᵐ[Measure.count] profile q hν x t := by
    rw [f_eq t ht]
    exact hu _
  have hr (t : ℝ) (ht : t∈Icc δ T) :
      ⇑(R t)=ᵐ[Measure.count] fouriermanMomentumRate Measure.count (wave q) ν (F t) := by
    rw [r_eq t ht,f_eq t ht]
    simpa only [pow_zero,one_smul] using (hs ⟨t,ht⟩).2
  have hF : (fun (t : Icc δ T) ξ => F t ξ)=(fun t ξ => U t ξ) :=
    funext fun t => congrArg (fun z : Modes q => (⇑z : Freq q → Velocity (q+2))) (f_eq t t.property)
  exact ⟨F,R,cf,cr,hf,hr,hF.symm ▸ hm,
    positive_time_readout q hν hd hlt a x hit F R cr hf hr⟩

/-- The original smooth initial datum supplies all closed-slab moments.
The strong equation extends to the relative endpoint at time zero. -/
theorem GGH_PERIODIC_HIT_CLOSED_EVOLUTION {ν T : ℝ} (hν : 0<ν) (hT : 0<T)
    (a : DataTower q) (x : Coordinate q)
    (hit : criticalDuhamelGraph (O4PeriodicGraph.product q hν) x =
      O4PeriodicGraph.heat q (a.val 0)) :
    CriticalCanonicalEvolution.Evolution Measure.count (wave q) ν 0 T (profile q hν x) := by
  have state := CriticalCanonicalRate.of_families Measure.count (freq q)
    (fun k => fouriermanWave (freq q k).ofLp) (measurable_of_countable _)
    (fun k => CriticalCanonicalRate.wave_norm (freq q k)) _
    (GGH_PERIODIC_HIT_CLOSED_FAMILIES q hν hT a x hit)
  rw [wave_eq q] at state
  exact CriticalCanonicalEvolution.of_initial_state Measure.count (wave q) ν T
    (profile q hν x) hT (measurable_of_countable _) (wave_sub q) state
    (fun δ hd hlt => positive_evolution q hν hd hlt (a.val 0) x hit)

theorem closed_smooth_moments {ν T : ℝ} (hν : 0<ν) (hT : 0<T)
    (a : DataTower q) (x : Coordinate q)
    (hit : criticalDuhamelGraph (O4PeriodicGraph.product q hν) x =
      O4PeriodicGraph.heat q (a.val 0)) :
    CriticalCanonicalTimeSmooth.SmoothOnMoments Measure.count (freq q)
      (Icc 0 T) (profile q hν x) := by
  obtain ⟨F,R,_,_,rep,rate,_,dF⟩ := GGH_PERIODIC_HIT_CLOSED_EVOLUTION q hν hT a x hit
  exact CriticalCanonicalTimeSmooth.of_evolution_closed Measure.count (freq q) (wave q)
    (measurable_of_countable _) (c:=2*Real.pi) (by positivity) (wave_norm q) (wave_sub q) ν hT _
    (GGH_PERIODIC_HIT_CLOSED_FAMILIES q hν hT a x hit) F R rep rate dF

/-- The original velocity and its pressure are jointly smooth up to
time zero, in the relative closed half-space topology. -/
theorem GGH_PERIODIC_HIT_CLOSED_SMOOTH {ν : ℝ} (hν : 0<ν)
    (a : DataTower q) (x : Coordinate q)
    (hit : criticalDuhamelGraph (O4PeriodicGraph.product q hν) x =
      O4PeriodicGraph.heat q (a.val 0)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space q => velocityField q hν x z.1 z.2)
      (Ici 0 ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × Space q => pressureField q hν x z.1 z.2)
      (Ici 0 ×ˢ univ) := by
  constructor
  · exact CriticalInitialSmooth.closed Measure.count (freq q) continuous_of_discreteTopology _
      (fun T hT => closed_smooth_moments q hν hT a x hit)
  · apply CriticalInitialSmooth.closed Measure.count (freq q) continuous_of_discreteTopology
    intro T hT
    exact CriticalPressurePolynomial.of_velocity Measure.count (wave q)
      (measurable_of_countable _) (freq q) (measurable_of_countable _) (freq_sub q)
      (profile q hν x) (closed_smooth_moments q hν hT a x hit)
      (fun t _ => profile_mem q hν x t)

private theorem profile_transverse {ν : ℝ} (hν : 0<ν) (x : Coordinate q) (t : ℝ) :
    ∀ᵐ k ∂(Measure.count : Measure (Freq q)),
      ⟪fouriermanWave (freq q k).ofLp,profile q hν x t k⟫_ℂ=0 := by
  apply Measure.ae_count_iff.mpr
  intro k
  by_cases hk : k=0
  · subst k
    simp [profile,zeroExtend]
  · let l : FourierTrace.Lattice (q+2) := ⟨k,hk⟩
    have e := Measure.ae_count_iff.mp (CriticalEuclidean.transverse G s
      (O4PeriodicAtlas.velocity q hν x t)) l
    rw [CriticalPhysical.wave_eq,profile,zeroExtend,dif_neg hk]
    exact e

private theorem profile_real {ν : ℝ} (hν : 0<ν) (x : Coordinate q) (t : ℝ) :
    CriticalPhysicalReality.RealField Measure.count (freq q) (profile q hν x t)
      (CriticalTracePressure.modes Measure.count (wave q) (profile q hν x t)) := by
  apply CriticalPhysicalReality.real_pair Measure.count (freq q) (freq_neg q)
    (wave q) _ _ (profile_mem q hν x t)
  · intro k
    exact CriticalPhysicalReality.wave_flip (fun i => (k i:ℝ))
  · apply Measure.ae_count_iff.mpr
    intro k
    by_cases hk : k=0
    · subst k
      simp [profile,zeroExtend]
    · have e := Measure.ae_count_iff.mp
        (CriticalPhysicalReality.hermitian_coefficients G s
          (O4PeriodicAtlas.velocity q hν x t)) (⟨k,hk⟩ : FourierTrace.Lattice (q+2))
      simpa only [profile,zeroExtend,dif_neg hk,dif_neg (neg_ne_zero.mpr hk)] using e

/-- Pointwise unforced momentum and incompressibility, with the actual
temporal derivative of the same velocity and arbitrary real pressure
gauge. No separate classical solution is chosen. -/
theorem GGH_PERIODIC_HIT_EQUATION {ν : ℝ} (hν : 0<ν)
    (a : DataTower q) (x : Coordinate q)
    (hit : criticalDuhamelGraph (O4PeriodicGraph.product q hν) x =
      O4PeriodicGraph.heat q (a.val 0)) {t : ℝ} (ht : 0<t) :
    CriticalClassicalMomentum.EquationAt ν (velocityField q hν x) (pressureField q hν x t) t := by
  let T := t+1
  have htT : t<T := by dsimp [T]; linarith
  have hT : 0<T := ht.trans htT
  obtain ⟨F,R,_,_,hf,hr,_,der⟩ := GGH_PERIODIC_HIT_CLOSED_EVOLUTION q hν hT a x hit
  have hc : t∈Icc 0 T := ⟨ht.le,htT.le⟩
  have bal := CriticalPhysical.physical_rate_slice Measure.count (freq q)
    (measurable_of_countable _) (freq_sub q) (ν:=ν) (profile q hν x t)
    (profile_mem q hν x t) (F t) (hf t hc)
    (profile_moments q hν a x hit ht.le) (profile_transverse q hν x t)
  rw [wave_eq q] at bal
  have real := profile_real q hν x t
  intro y
  have hx := (CriticalCanonicalEvolution.synthesis Measure.count
    (freq q) (measurable_of_countable _) hc y hf (der t hc)).hasDerivAt
      (Icc_mem_nhds ht htT)
  have rate : fouriermanSynthesis Measure.count (freq q) (R t) y =
      fouriermanSynthesis Measure.count (freq q)
        (fouriermanMomentumRate Measure.count (wave q) ν (F t)) y := by
    apply integral_congr_ae
    filter_upwards [hr t hc] with k hk
    rw [hk]
  refine ⟨(real y).1,(real y).2,hx.differentiableAt,(bal 0 y).1,?_⟩
  intro c i
  change (deriv (fun z => velocityField q hν x z y) t) i + _ + _ = _
  rw [show deriv (fun z => velocityField q hν x z y) t =
    fouriermanSynthesis Measure.count (freq q) (R t) y from hx.deriv,rate]
  exact (bal (c:ℂ) y).2 i

/-- The registered classical NSE conclusion for every admitted smooth
periodic datum. The two syntheses are periodic on the actual unit torus,
and have the original profile at time zero. -/
theorem GGH_PERIODIC_HIT_CLASSICAL {ν : ℝ} (hν : 0<ν)
    (a : DataTower q) (x : Coordinate q)
    (hit : criticalDuhamelGraph (O4PeriodicGraph.product q hν) x =
      O4PeriodicGraph.heat q (a.val 0)) :
    D4_CRITICAL.Classical ν (velocityField q hν x) (pressureField q hν x) ∧
      (∀ t y k, velocityField q hν x t (y+freq q k)=velocityField q hν x t y ∧
        pressureField q hν x t (y+freq q k)=pressureField q hν x t y) ∧
      ∀ k : Freq q, ∀ i : Fin (q+2),
        profile q hν x 0 k i=ModifiedNSE.Physical.coeff (decodeTower q a).val k i := by
  obtain ⟨hu,hp⟩ := GGH_PERIODIC_HIT_CLOSED_SMOOTH q hν a x hit
  have sub : Ioi (0:ℝ) ×ˢ (univ : Set (Space q)) ⊆ Ici (0:ℝ) ×ˢ univ :=
    fun z hz => ⟨hz.1.le,hz.2⟩
  refine ⟨⟨hu.mono sub,hp.mono sub,fun t ht =>
    GGH_PERIODIC_HIT_EQUATION q hν a x hit ht⟩,?_,profile_initial q hν a x hit⟩
  intro t y k
  exact ⟨CriticalClassicalMomentum.lattice_periodic _ y k,
    CriticalClassicalMomentum.lattice_periodic _ y k⟩

#check @homogeneous_frequency_balance
#check @positive_time_readout
#check @GGH_PERIODIC_HIT_CLOSED_EVOLUTION
#check @GGH_PERIODIC_HIT_CLOSED_SMOOTH
#check @GGH_PERIODIC_HIT_EQUATION
#check @GGH_PERIODIC_HIT_CLASSICAL

end
end AttackOnStokes.Bridges.O4PeriodicMomentum
