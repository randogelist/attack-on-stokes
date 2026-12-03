import Spine.Bridges.CriticalCanonicalTimeSmooth
import Spine.Bridges.CriticalJointSynthesis

namespace AttackOnStokes.Bridges.CriticalInitialSmooth

open MeasureTheory Set Filter FourierTrace StokesSpectrum CriticalEndpoint CriticalMetric CriticalLifetime
open CriticalVelocityContinuity CriticalVelocityIntegrability CriticalSmoothingTrace CriticalPositiveContinuity
open CriticalCanonicalTimeSmooth Mejor.Fourierman
open scoped ENNReal Interval Topology ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- Smooth-core data in the native Hilbert chart: every polynomial spatial moment of the
actual initial Fourier modes is square integrable. This condition refers only to the datum. -/
def SmoothData {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {M : Model d Ω}
    (W : Radius M) (a : H M) : Prop :=
  ∀ j : ℕ, MemLp (fun ξ => W.ρ ξ ^ j • modes a ξ) 2 M.μ

/-- Each native solenoidal Fourier truncation belongs to the all-orders initial data class. -/
theorem cut_smooth {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {M : Model d Ω}
    (W : Radius M) (a : H M) (N : ℕ) : SmoothData W ((scale M).cut N a) := by
  intro j
  let g : Ω → ℝ := fun ξ => if M.m ξ ≤ N then W.ρ ξ^j * Real.sqrt (M.m ξ) else 0
  have bounded : MemLp g ∞ M.μ := by
    apply memLp_top_of_bound ((Measurable.ite (measurableSet_le M.meas measurable_const)
      ((W.meas.pow_const j).mul M.meas.sqrt) measurable_const).aestronglyMeasurable)
      ((Real.sqrt N)^j * Real.sqrt N)
    apply Filter.Eventually.of_forall
    intro ξ
    change ‖g ξ‖ ≤ (Real.sqrt N)^j * Real.sqrt N
    by_cases h : M.m ξ ≤ N
    · have hq := Real.sqrt_le_sqrt h
      rw [show g ξ = W.ρ ξ^j * Real.sqrt (M.m ξ) by simp [g,h],
        Real.norm_of_nonneg (mul_nonneg (pow_nonneg (W.nonneg _) _) (Real.sqrt_nonneg _))]
      exact mul_le_mul (pow_le_pow_left₀ (W.nonneg _) ((W.bound _).trans hq) j)
        hq (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _)
    · simp [g,h,mul_nonneg (pow_nonneg (Real.sqrt_nonneg (N:ℝ)) j) (Real.sqrt_nonneg (N:ℝ))]
  let sym : Symbol M := ⟨g,bounded,fun ξ => by simp [g,M.even,W.even]⟩
  refine (memLp_congr_ae ?_).mp (Lp.memLp (multiplier M sym a).val)
  filter_upwards [multiplier_ae M sym a,multiplier_ae M (cut M N) a] with ξ h hc
  change (multiplier M sym a).val ξ = W.ρ ξ^j • (Real.sqrt (M.m ξ) • (multiplier M (cut M N) a).val ξ)
  rw [h,hc]
  by_cases hn : M.m ξ ≤ N <;> simp [sym,g,cut,hn,smul_smul]

/-- These smooth initial data form a dense core in the original constrained
Hilbert space, with the original solenoidality and Hermitian symmetry preserved. -/
theorem dense_smooth {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {M : Model d Ω} (W : Radius M) :
    Dense {a : H M | SmoothData W a} := by
  intro a
  exact mem_closure_of_tendsto ((scale M).strong a) (Filter.Eventually.of_forall (cut_smooth W a))

theorem euclidean_families (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalEuclidean.M n))
    (small : CriticalDomainBudget.euclideanD n * ‖Q (physical _ true) n a‖ < ν)
    (smooth : SmoothData (physical _ true) a) {T : ℝ} (hT : 0 < T) (j : ℕ) :
    UniformL1 volume 0 T (fun t ξ => (1+‖ξ‖)^j • coefficients _ ((n:ℝ)/2)
      (velocity _ true (SpatialFlux.Euclidean.B n) hν a t) ξ) := by
  obtain ⟨p,hS,he,sol,agree,_,_⟩ := (CriticalGlobal.euclidean n hν a small).1 T hT
  exact CriticalVelocityContinuity.euclidean _
    (of_initial_orders _ _ _ _ (CriticalRadialContinuity.euclidean n) hS hν p sol _ agree
      (he.symm ▸ smooth)) _ (by positivity) j

theorem periodic_families (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalPeriodic.M n false))
    (small : CriticalDomainBudget.periodicD n * ‖Q (physical _ true) n a‖ < ν)
    (smooth : SmoothData (physical _ true) a) {T : ℝ} (hT : 0 < T) (j : ℕ) :
    UniformL1 Measure.count 0 T (fun t k => (1+‖latticeFrequency k‖)^j •
      CriticalSpatialSynthesis.periodicCoefficients n (velocity _ true (SpatialFlux.Periodic.B n false) hν a t) k) := by
  let u := velocity _ true (SpatialFlux.Periodic.B n false) hν a
  obtain ⟨p,hS,he,sol,agree,_,_⟩ := (CriticalGlobal.periodic n hν a small).1 T hT
  have hu := of_initial_orders _ _ _ _ (CriticalRadialContinuity.periodic n false) hS hν p sol u agree
    (he.symm ▸ smooth)
  obtain ⟨v,C,cv,rep⟩ := CriticalVelocityFamilies.full
    (CriticalVelocityContinuity.periodic_sub false u hu ((n:ℝ)/2) (by positivity) j)
  refine ⟨v,C,cv,fun t => ⟨(rep t).1,?_⟩⟩
  apply (rep t).2.trans
  apply Filter.Eventually.of_forall
  intro k
  by_cases hk : k=0 <;> simp [CriticalVelocityFamilies.zeroExtend,CriticalSpatialSynthesis.periodicCoefficients,hk,u]

/-- The actual Euclidean momentum is the strong Fourier L¹ derivative up to the initial endpoint. -/
theorem euclidean_evolution (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalEuclidean.M n))
    (small : CriticalDomainBudget.euclideanD n * ‖Q (physical _ true) n a‖ < ν)
    (smooth : SmoothData (physical _ true) a) {T : ℝ} (hT : 0 < T) :
    CriticalCanonicalEvolution.Evolution volume (fun ξ : FourierTrace.Euclidean (n+2) => fouriermanWave ξ.ofLp) ν 0 T (fun t => coefficients _ ((n:ℝ)/2)
      (velocity _ true (SpatialFlux.Euclidean.B n) hν a t)) := by
  let freq := id (α:=FourierTrace.Euclidean (n+2))
  let wave := fun z : FourierTrace.Euclidean (n+2) => fouriermanWave z.ofLp
  have hw : Measurable wave := by unfold wave fouriermanWave; fun_prop
  have sub := CriticalCanonicalRate.wave_sub freq (fun _ _ => rfl)
  have moments := euclidean_families n hν a small smooth hT
  have state := CriticalCanonicalRate.of_families volume freq wave hw CriticalCanonicalRate.wave_norm _ moments
  exact CriticalCanonicalEvolution.of_initial_state volume wave ν T _ hT hw sub state
    (fun b hb hbT => CriticalCanonicalEvolution.euclidean n hν a small hb hbT)

/-- Every temporal derivative extends to time zero at every spatial Fourier order. -/
theorem euclidean (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalEuclidean.M n))
    (small : CriticalDomainBudget.euclideanD n * ‖Q (physical _ true) n a‖ < ν)
    (smooth : SmoothData (physical _ true) a) {T : ℝ} (hT : 0 < T) :
    SmoothOnMoments volume id (Icc 0 T) (fun t => coefficients _ ((n:ℝ)/2)
      (velocity _ true (SpatialFlux.Euclidean.B n) hν a t)) := by
  let freq := id (α:=FourierTrace.Euclidean (n+2))
  let wave := fun z : FourierTrace.Euclidean (n+2) => fouriermanWave z.ofLp
  have hw : Measurable wave := by unfold wave fouriermanWave; fun_prop
  have sub := CriticalCanonicalRate.wave_sub freq (fun _ _ => rfl)
  have moments := euclidean_families n hν a small smooth hT
  obtain ⟨F,R,_,_,rep,rate,_,dF⟩ := euclidean_evolution n hν a small smooth hT
  exact of_evolution_closed volume freq wave hw (c:=2*Real.pi) (by positivity)
    CriticalCanonicalRate.wave_norm sub ν hT _ moments F R rep rate dF

/-- The strong derivative on the full integer lattice agrees with the physical momentum at time zero. -/
theorem periodic_evolution (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalPeriodic.M n false))
    (small : CriticalDomainBudget.periodicD n * ‖Q (physical _ true) n a‖ < ν)
    (smooth : SmoothData (physical _ true) a) {T : ℝ} (hT : 0 < T) :
    CriticalCanonicalEvolution.Evolution Measure.count (fun k : Fin (n+2) → ℤ => fouriermanWave (latticeFrequency k).ofLp) ν 0 T (fun t =>
      CriticalSpatialSynthesis.periodicCoefficients n (velocity _ true (SpatialFlux.Periodic.B n false) hν a t)) := by
  let wave := fun z : Fin (n+2) → ℤ => fouriermanWave (latticeFrequency z).ofLp
  have hw : Measurable wave := measurable_of_countable _
  have sub (x y : Fin (n+2) → ℤ) : latticeFrequency (x-y) = latticeFrequency x - latticeFrequency y := by
    ext i; simp [latticeFrequency]
  have hs := CriticalCanonicalRate.wave_sub latticeFrequency sub
  have hn := fun k : Fin (n+2) → ℤ => CriticalCanonicalRate.wave_norm (latticeFrequency k)
  have moments := periodic_families n hν a small smooth hT
  have state := CriticalCanonicalRate.of_families Measure.count latticeFrequency wave hw hn _ moments
  exact CriticalCanonicalEvolution.of_initial_state Measure.count wave ν T _ hT hw hs state
    (fun b hb hbT => CriticalCanonicalEvolution.periodic n hν a small hb hbT)

/-- Every weighted temporal derivative extends to the initial time on the full lattice. -/
theorem periodic (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalPeriodic.M n false))
    (small : CriticalDomainBudget.periodicD n * ‖Q (physical _ true) n a‖ < ν)
    (smooth : SmoothData (physical _ true) a) {T : ℝ} (hT : 0 < T) :
    SmoothOnMoments Measure.count latticeFrequency (Icc 0 T) (fun t =>
      CriticalSpatialSynthesis.periodicCoefficients n (velocity _ true (SpatialFlux.Periodic.B n false) hν a t)) := by
  let wave := fun z : Fin (n+2) → ℤ => fouriermanWave (latticeFrequency z).ofLp
  have hw : Measurable wave := measurable_of_countable _
  have sub (x y : Fin (n+2) → ℤ) : latticeFrequency (x-y) = latticeFrequency x - latticeFrequency y := by
    ext i; simp [latticeFrequency]
  have hs := CriticalCanonicalRate.wave_sub latticeFrequency sub
  have hn := fun k : Fin (n+2) → ℤ => CriticalCanonicalRate.wave_norm (latticeFrequency k)
  have moments := periodic_families n hν a small smooth hT
  obtain ⟨F,R,_,_,rep,rate,_,dF⟩ := periodic_evolution n hν a small smooth hT
  exact of_evolution_closed _ latticeFrequency wave hw (c:=2*Real.pi) (by positivity) hn
    hs ν hT _ moments F R rep rate dF

/-- Finite closed-slab Fourier moment curves control the joint physical synthesis
on the entire closed time half-space, using relative neighborhoods at the initial time. -/
theorem closed {d : ℕ} {G E : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (μ : Measure G)
    (freq : G → EuclideanSpace ℝ (Fin d)) (hf : Continuous freq) (F : ℝ → G → E)
    (hm : ∀ T : ℝ, 0<T → ∀ j : ℕ, ∃ U : ℝ → Lp E 1 μ, ContDiffOn ℝ ∞ U (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, ⇑(U t) =ᵐ[μ] fun ξ => (1+‖freq ξ‖)^j • F t ξ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin d) => fouriermanSynthesis μ freq (F z.1) z.2)
      (Ici 0 ×ˢ univ) := by
  intro z hz
  have ht := hz.1
  let T := z.1+1
  have hlt : z.1 < T := by dsimp [T]; linarith
  have hT := ht.trans_lt hlt
  have hs := CriticalJointSynthesis.smooth μ freq hf (Icc 0 T) F (hm T hT)
  apply (hs z ⟨⟨ht,hlt.le⟩,trivial⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((continuous_fst : Continuous (Prod.fst : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds hlt))] with y hy hyt
  exact ⟨⟨hy.1,hyt.le⟩,trivial⟩

/-- Joint spacetime C∞ of the ordinary Euclidean critical small-data velocity up to time zero. -/
theorem euclidean_spacetime (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalEuclidean.M n))
    (small : CriticalDomainBudget.euclideanD n * ‖Q (physical _ true) n a‖ < ν)
    (smooth : SmoothData (physical _ true) a) :
    ContDiffOn ℝ ∞ (fun z : ℝ × FourierTrace.Euclidean (n+2) =>
      fouriermanSynthesis volume id (coefficients _ ((n:ℝ)/2)
        (velocity _ true (SpatialFlux.Euclidean.B n) hν a z.1)) z.2) (Ici 0 ×ˢ univ) :=
  closed volume id continuous_id _ (fun _ hT => euclidean n hν a small smooth hT)

/-- Joint spacetime C∞ of the ordinary periodic critical small-data velocity, with the
zero mode kept, on the full closed time half-space. -/
theorem periodic_spacetime (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalPeriodic.M n false))
    (small : CriticalDomainBudget.periodicD n * ‖Q (physical _ true) n a‖ < ν)
    (smooth : SmoothData (physical _ true) a) :
    ContDiffOn ℝ ∞ (fun z : ℝ × FourierTrace.Euclidean (n+2) =>
      fouriermanSynthesis Measure.count latticeFrequency (CriticalSpatialSynthesis.periodicCoefficients n
        (velocity _ true (SpatialFlux.Periodic.B n false) hν a z.1)) z.2) (Ici 0 ×ˢ univ) :=
  closed (Measure.count : Measure (Fin (n+2) → ℤ)) latticeFrequency continuous_of_discreteTopology _
    (fun _ hT => periodic n hν a small smooth hT)

#print axioms dense_smooth
#print axioms euclidean_evolution
#print axioms periodic_evolution
#print axioms euclidean_spacetime
#print axioms periodic_spacetime
#print axioms euclidean
#print axioms periodic

end
end AttackOnStokes.Bridges.CriticalInitialSmooth
