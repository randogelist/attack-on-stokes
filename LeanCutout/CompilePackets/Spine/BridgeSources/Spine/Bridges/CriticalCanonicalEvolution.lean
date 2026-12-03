import Spine.Bridges.CriticalPeriodicTime
import Spine.Bridges.CriticalCanonicalRate
import Spine.Bridges.CriticalPhysical

namespace AttackOnStokes.Bridges.CriticalCanonicalEvolution
open MeasureTheory Set Filter FourierTrace StokesSpectrum CriticalEndpoint CriticalLifetime CriticalMetric
open CriticalVelocityIntegrability CriticalVelocityFamilies Mejor.Fourierman
open scoped ENNReal Interval Topology ContDiff InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1100000

variable {d : ℕ} {G : Type*} [MeasurableSpace G]
variable [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
variable (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant] (wave : G → Velocity d)
variable (ν δ T : ℝ) (f : ℝ → G → Velocity d)
abbrev Modes (μ : Measure G) (d : ℕ) := Lp (Velocity d) 1 μ

/-- A single continuous physical Fourier velocity and its continuous momentum rate
on a compact positive time interval, with the time derivative and every spatial
moment of that same velocity. The maps have domain ℝ so local temporal calculus
uses the original time coordinate. -/
def Evolution : Prop := ∃ F R : ℝ → Modes μ d, ContinuousOn F (Icc δ T) ∧ ContinuousOn R (Icc δ T) ∧
  (∀ t ∈ Icc δ T, ⇑(F t) =ᵐ[μ] f t) ∧
  (∀ t ∈ Icc δ T, ⇑(R t) =ᵐ[μ] fouriermanMomentumRate μ wave ν (F t)) ∧
  FouriermanUniformMoments μ wave (fun (t : Icc δ T) ξ => F t ξ) ∧
  (∀ t ∈ Icc δ T, HasDerivWithinAt F (R t) (Icc δ T) t)

private def extend {E : Type*} [Zero E] {a b : ℝ} (F : Icc a b → E) (t : ℝ) : E :=
  if ht : t ∈ Icc a b then F ⟨t,ht⟩ else 0
private theorem extend_at {E : Type*} [Zero E] {a b : ℝ} (F : Icc a b → E) {t : ℝ} (ht : t ∈ Icc a b) :
    extend F t = F ⟨t,ht⟩ := dif_pos ht
private theorem extend_cont {E : Type*} [Zero E] [TopologicalSpace E] {a b : ℝ} {F : Icc a b → E} (cF : Continuous F) :
    ContinuousOn (extend F) (Icc a b) :=
  continuousOn_iff_continuous_domRestrict.mpr (cF.congr fun t => (extend_at F t.property).symm)

private theorem fromState (hw : Measurable wave) (sub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖)
    (state : CriticalCanonicalRate.State μ wave δ T f)
    (time : ∀ F R : ℝ → Modes μ d, ContinuousOn R (Icc δ T) →
      (∀ t ∈ Icc δ T, ⇑(F t) =ᵐ[μ] f t) → (∀ t ∈ Icc δ T, ⇑(R t) =ᵐ[μ] fouriermanMomentumRate μ wave ν (F t)) →
      ∀ t ∈ Icc δ T, HasDerivWithinAt F (R t) (Icc δ T) t) :
    Evolution μ wave ν δ T f := by
  obtain ⟨U,cu,hu,hm⟩ := state
  obtain ⟨S,_,cs,hs⟩ := fourierman_weighted_momentum_rate μ wave hw sub ν U cu hm 0
  have F (t : ℝ) (ht : t ∈ Icc δ T) : ⇑(extend U t) =ᵐ[μ] f t := by rw [extend_at U ht]; exact hu _
  have R (t : ℝ) (ht : t ∈ Icc δ T) : ⇑(extend S t) =ᵐ[μ] fouriermanMomentumRate μ wave ν (extend U t) := by
    rw [extend_at U ht,extend_at S ht]
    simpa using (hs ⟨t,ht⟩).2
  have HH : (fun (t : Icc δ T) ξ => extend U t ξ) = (fun t ξ => U t ξ) :=
    funext fun t => congrArg (fun z : Modes μ d => (⇑z : G → Velocity d)) (extend_at U t.property)
  exact ⟨extend U,extend S,extend_cont cu,extend_cont cs,F,R,HH.symm ▸ hm,time _ _ (extend_cont cs) F R⟩

/-- The strong derivative on interior positive slabs extends to the initial endpoint when
the actual Fourier state and its moments are continuous up to the initial time. -/
theorem of_initial_state (hT : 0 < T) (hw : Measurable wave)
    (sub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖)
    (state : CriticalCanonicalRate.State μ wave 0 T f)
    (localSol : ∀ b, 0<b → b<T → Evolution μ wave ν b T f) :
    Evolution μ wave ν 0 T f := by
  apply fromState μ wave ν 0 T f hw sub state
  intro F R cr hf hr
  obtain ⟨U,cu,hu,_⟩ := state
  have cf : ContinuousOn F (Icc 0 T) := continuousOn_iff_continuous_domRestrict.mpr
    (cu.congr fun t => Lp.ext ((hu t).trans (hf t t.property).symm))
  have interior (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt F (R t) t := by
    obtain ⟨b,hb,hbt⟩ := exists_between ht.1
    obtain ⟨V,S,_,_,hv,hs,_,der⟩ := localSol b hb (hbt.trans ht.2)
    have eq (z : ℝ) (hz : z ∈ Icc b T) : F z = V z :=
      Lp.ext ((hf z ⟨hb.le.trans hz.1,hz.2⟩).trans (hv z hz).symm)
    have hti : t ∈ Icc b T := ⟨hbt.le,ht.2.le⟩
    have d := (der t hti).hasDerivAt (Icc_mem_nhds hbt ht.2)
    have near : F =ᶠ[𝓝 t] V := by
      filter_upwards [Icc_mem_nhds hbt ht.2] with z hz
      exact eq z hz
    apply (d.congr_of_eventuallyEq near).congr_deriv
    apply Lp.ext
    have r := hr t (Ioo_subset_Icc_self ht)
    rw [eq t hti] at r
    exact (hs t hti).trans r.symm
  apply GraphReadout.derivativeOfZeroResidual hT F R cr (0 : ℝ) rfl (fun _ _ => 0) (fun _ => rfl)
  intro t ht
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (cf.mono (Icc_subset_Icc_right ht.2))
    (fun z hz => interior z ⟨hz.1,hz.2.trans_le ht.2⟩)
    ((cr.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
  rw [hi]
  abel

private theorem standardWave (z : EuclideanSpace ℝ (Fin d)) : fouriermanWave z.ofLp = FluxEnergy.wave z := by
  ext i; simp [fouriermanWave,FluxEnergy.wave,Complex.real_smul]

private theorem narrow {a b : ℝ} (ha : 0 ≤ a) {P : ℝ → Prop} (hp : ∀ᵐ t ∂volume.restrict (Icc 0 b), P t) :
    ∀ᵐ t ∂volume.restrict (Icc a b), P t := ae_mono (Measure.restrict_mono (Icc_subset_Icc_left ha) le_rfl) hp

private theorem euclideanTime (n : ℕ) {ν δ T : ℝ} (hd : 0 < δ) (hlt : δ < T) (hν : 0 < ν)
    (p : Slab (SpatialFlux.Euclidean.m n) T) (hT : 0 < T)
    (sol : solves _ true (-(SpatialFlux.Euclidean.B n)) hT hν p)
    (F R : ℝ → Modes (volume : Measure (FourierTrace.Euclidean (n+2))) (n+2))
    (cr : ContinuousOn R (Icc δ T))
    (hf : ∀ t ∈ Icc δ T, ⇑(F t) =ᵐ[volume] coefficients _ ((n:ℝ)/2) (trace _ hT p t))
    (hr : ∀ t ∈ Icc δ T, ⇑(R t) =ᵐ[volume] fouriermanMomentumRate volume (SpatialFlux.Euclidean.k n) ν (F t)) :
    ∀ t ∈ Icc δ T, HasDerivWithinAt F (R t) (Icc δ T) t := by
  apply CriticalSynthesisTime.euclidean n hT hν p sol hd hlt _ F R cr hf
  let M := SpatialFlux.Euclidean.m n
  let s : ℝ := (n:ℝ)/2
  have he := middle_trace (M:=M) s hT p
  have src := CriticalPhysical.Euclidean.spectral_rate n hT hν p sol
  filter_upwards [narrow hd.le he,narrow hd.le src,ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=δ) (b:=T))] with t hm hs ht
  have ea : SpatialFlux.alpha n = s+1/2 := by dsimp [SpatialFlux.alpha,s]; ring
  have raw : SpatialFlux.Euclidean.raw n (mid M p t) =ᵐ[volume] coefficients M s (trace M hT p t) := by
    change coefficients M (SpatialFlux.alpha n) (mid M p t) =ᵐ[M.μ] coefficients M s (trace M hT p t)
    rw [ea]
    exact hm
  exact (hr t ht).trans (hs (F t) ((hf t ht).trans raw.symm)).symm

/-- The canonical small-data Euclidean velocity differentiates strongly in physical
Fourier L¹ at every positive time, with its projected nonlinear physical momentum rate. -/
theorem euclidean (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalEuclidean.M n))
    (small : CriticalDomainBudget.euclideanD n * ‖Q (physical _ true) n a‖ < ν)
    {δ T : ℝ} (hd : 0 < δ) (hlt : δ < T) :
    Evolution volume (fun z : FourierTrace.Euclidean (n+2) => fouriermanWave z.ofLp) ν δ T
      (fun t => coefficients _ ((n:ℝ)/2) (velocity _ true (SpatialFlux.Euclidean.B n) hν a t)) := by
  apply fromState _ _ _ _ _ _ (by unfold fouriermanWave; fun_prop) (CriticalCanonicalRate.wave_sub id (fun _ _ => rfl))
    (CriticalCanonicalRate.euclidean n hν a small hd hlt.le)
  intro F R cr hf hr
  obtain ⟨p,hT,_,sol,agree,_,_⟩ := (CriticalGlobal.euclidean n hν a small).1 T (hd.trans hlt)
  have kw : (fun z : FourierTrace.Euclidean (n+2) => fouriermanWave z.ofLp) = SpatialFlux.Euclidean.k n := funext standardWave
  simp only [id_eq] at hr
  rw [kw] at hr
  apply euclideanTime n hd hlt hν p hT sol F R cr _ hr
  intro t ht
  rw [agree (Icc_subset_Icc_left hd.le ht)]
  exact hf t ht

private theorem periodicTime (n : ℕ) {ν δ T : ℝ} (hd : 0 < δ) (hlt : δ < T) (hν : 0 < ν)
    (p : Slab (SpatialFlux.Periodic.m n false) T) (hT : 0 < T)
    (sol : solves _ true (-(SpatialFlux.Periodic.B n false)) hT hν p)
    (F R : ℝ → Modes (Measure.count : Measure (Fin (n+2) → ℤ)) (n+2)) (cr : ContinuousOn R (Icc δ T))
    (hf : ∀ t ∈ Icc δ T, ⇑(F t) = zeroExtend (coefficients _ ((n:ℝ)/2) (trace _ hT p t)))
    (hr : ∀ t ∈ Icc δ T, ⇑(R t) =ᵐ[Measure.count] fouriermanMomentumRate Measure.count (SpatialFlux.Periodic.k n) ν (F t)) :
    ∀ t ∈ Icc δ T, HasDerivWithinAt F (R t) (Icc δ T) t := by
  apply CriticalPeriodicTime.full n false hT hν p sol hd hlt _ F R cr hf
  let M := SpatialFlux.Periodic.m n false
  let s : ℝ := (n:ℝ)/2
  have he := middle_trace (M:=M) s hT p
  have src := CriticalPhysical.Periodic.spectral_rate n hT hν p sol
  filter_upwards [narrow hd.le he,narrow hd.le src,ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=δ) (b:=T))] with t hm hs ht
  have ea : SpatialFlux.alpha n = s+1/2 := by dsimp [SpatialFlux.alpha,s]; ring
  have raw : ⇑(F t) =ᵐ[Measure.count] SpatialFlux.Periodic.raw n false (mid M p t) := by
    apply Measure.ae_count_iff.mpr
    intro k
    rw [hf t ht]
    by_cases hz : k=0
    · subst k; rw [SpatialFlux.Periodic.raw_zero]; exact dif_pos rfl
    · let j : FourierTrace.Lattice (n+2) := ⟨k,hz⟩
      change zeroExtend _ j.val = SpatialFlux.Periodic.raw n false (mid M p t) j.val
      rw [SpatialFlux.Periodic.raw_sub]
      change (if h : j.val=0 then (0 : Velocity (n+2)) else coefficients M s (trace M hT p t) ⟨j.val,h⟩) =
        coefficients M (SpatialFlux.alpha n) (mid M p t) j
      rw [dif_neg j.property,ea]
      exact (Measure.ae_count_iff.mp hm j).symm
  have eq := (hr t ht).trans (hs (F t) raw).symm
  exact funext (Measure.ae_count_iff.mp eq)

/-- The same strong temporal evolution on the full integer Fourier lattice, preserving
the zero mode of the periodic velocity and of its physical momentum rate. -/
theorem periodic (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalPeriodic.M n false))
    (small : CriticalDomainBudget.periodicD n * ‖Q (physical _ true) n a‖ < ν)
    {δ T : ℝ} (hd : 0 < δ) (hlt : δ < T) :
    Evolution Measure.count (fun z : Fin (n+2) → ℤ => fouriermanWave (latticeFrequency z).ofLp) ν δ T
      (fun t => CriticalSpatialSynthesis.periodicCoefficients n (velocity _ true (SpatialFlux.Periodic.B n false) hν a t)) := by
  have sub (x y : Fin (n+2) → ℤ) : latticeFrequency (x-y) = latticeFrequency x - latticeFrequency y := by
    ext i; simp [latticeFrequency]
  apply fromState _ _ _ _ _ _ (measurable_of_countable _) (CriticalCanonicalRate.wave_sub latticeFrequency sub)
    (CriticalCanonicalRate.periodic n hν a small hd hlt.le)
  intro F R cr hf hr
  obtain ⟨p,hT,_,sol,agree,_,_⟩ := (CriticalGlobal.periodic n hν a small).1 T (hd.trans hlt)
  have kw : (fun z : Fin (n+2) → ℤ => fouriermanWave (latticeFrequency z).ofLp) = SpatialFlux.Periodic.k n :=
    funext fun z => standardWave (latticeFrequency z)
  rw [kw] at hr
  apply periodicTime n hd hlt hν p hT sol F R cr _ hr
  intro t ht
  rw [agree (Icc_subset_Icc_left hd.le ht)]
  exact funext (Measure.ae_count_iff.mp (hf t ht))

omit [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ] [μ.IsAddRightInvariant] in
/-- The synchronized Fourier state and rate may be synthesized at any spatial point.
The resulting derivative is that of the actual physical velocity in the time variable. -/
theorem synthesis {f : ℝ → G → Velocity d} {F R : ℝ → Modes μ d}
    (freq : G → EuclideanSpace ℝ (Fin d)) (hfreq : Measurable freq) {δ T t : ℝ}
    (ht : t ∈ Icc δ T) (x : EuclideanSpace ℝ (Fin d))
    (hf : ∀ z ∈ Icc δ T, ⇑(F z) =ᵐ[μ] f z) (der : HasDerivWithinAt F (R t) (Icc δ T) t) :
    HasDerivWithinAt (fun z => fouriermanSynthesis μ freq (f z) x)
      (fouriermanSynthesis μ freq (R t) x) (Icc δ T) t := by
  have eq (z : ℝ) (hz : z ∈ Icc δ T) : fouriermanSynthesis μ freq (f z) x = fouriermanSynthesis μ freq (F z) x := by
    apply integral_congr_ae
    filter_upwards [hf z hz] with ξ e
    rw [e]
  exact (CriticalSynthesisTime.derivative μ freq hfreq x der).congr eq (eq t ht)

#print axioms periodic
#print axioms synthesis

#print axioms euclidean
end
end AttackOnStokes.Bridges.CriticalCanonicalEvolution
