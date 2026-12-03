import Spine.Bridges.CriticalRadialContinuity
import Spine.Bridges.CriticalInteriorPhysical

namespace AttackOnStokes.Bridges.CriticalPositiveContinuity
open MeasureTheory Set FourierTrace StokesSpectrum CriticalEndpoint CriticalMetric CriticalSmoothingTrace
open CriticalInteriorOrders CriticalRestartRestriction CriticalLifetime
open scoped ENNReal Interval Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1200000
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {M : Model d Ω}

/-- A physical Fourier weight with a single strongly continuous and uniformly bounded
representative for all times in a compact interval. -/
def Uniform (W : Radius M) (j : ℕ) (u : ℝ → H M) (a b : ℝ) : Prop :=
  ∃ (w : Icc a b → Field M) (C : ℝ), Continuous w ∧ ∀ t,
    ‖w t‖ ≤ C ∧ ⇑(w t) =ᵐ[M.μ] fun ξ => W.ρ ξ ^ j • (u t).val ξ

private theorem base (W : Radius M) {u : ℝ → H M} {δ T : ℝ}
    (c : ContinuousOn u (Icc δ T)) : Uniform W 0 u δ T := by
  let w := fun t : Icc δ T => (u t.val).val
  have cw : Continuous w := (solenoidal M).subtypeL.continuous.comp (continuousOn_iff_continuous_domRestrict.mp c)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=δ) (b:=T)).exists_bound_of_continuousOn c
  exact ⟨w,C,cw,fun t => ⟨hC t t.property,.of_forall fun ξ => by simp [w]⟩⟩

private theorem transport (W : Radius M) {j : ℕ} {u v : ℝ → H M} {δ T : ℝ}
    (hc : Uniform W j u δ T) (agree : EqOn u v (Icc δ T)) : Uniform W j v δ T := by
  obtain ⟨w,C,c,rep⟩ := hc
  refine ⟨w,C,c,fun t => ⟨(rep t).1,?_⟩⟩
  rw [← agree t.property]
  exact (rep t).2

def SlabUniform (M : Model d Ω) (b : Bool) (B : H M →L[ℝ] H M →L[ℝ] H M) (W : Radius M) : Prop :=
  ∀ {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (p : Slab M T),
    solves M b (-B) hT hν p → ∀ {δ : ℝ}, 0 < δ → δ ≤ T → ∀ j, Uniform W j (trace M hT p) δ T

private theorem of_gains (M : Model d Ω) (b : Bool) (B : H M →L[ℝ] H M →L[ℝ] H M) (W : Radius M)
    (gain : CriticalGraphOrbit.Gains M b B W) (readout : CriticalRadialContinuity.UniformGain M b B W) :
    SlabUniform M b B W := by
  intro T ν hT hν x hx δ hd hle j
  cases j with
  | zero =>
    exact base W ((StokesEvaluation.trace_cont (scale M) hT x).mono
      (Icc_subset_Icc_left hd.le))
  | succ j =>
    obtain ⟨r,hr,good⟩ := good_slices W b (-B) hν hT
      (fun {S} hS p sol k hm => gain S ν hS hν p sol k hm) x hx hd hle j
    have hrT := hr.2.trans_le hle
    have hS : 0 < T-r := sub_pos.mpr hrT
    have fits : r+(T-r) ≤ T := by linarith
    let y := suffix (scale M) hT hS hr.1.le fits x
    have sy := suffix_solves M b (-B) hT hS hr.1.le fits hν x hx
    obtain ⟨w,C,c,rep⟩ := readout hS hν y sy j good
    let shift : Icc δ T → Icc 0 (T-r) := fun t => ⟨t.val-r,
      sub_nonneg.mpr (hr.2.le.trans t.property.1),sub_le_sub_right t.property.2 r⟩
    have cs : Continuous shift := (continuous_subtype_val.sub continuous_const).subtype_mk _
    refine ⟨w ∘ shift,C,c.comp cs,fun t => ⟨(rep (shift t)).1,?_⟩⟩
    have agree := suffix_trace (scale M) hT hS hr.1.le fits x (shift t).property
    change trace M hS y (t.val-r) = trace M hT x ((t.val-r)+r) at agree
    rw [sub_add_cancel] at agree
    have hh := (rep (shift t)).2
    change ⇑(w (shift t)) =ᵐ[M.μ] fun ξ => W.ρ ξ^(j+1) • (trace M hS y (t.val-r)).val ξ at hh
    exact agree ▸ hh

/-- An initially smooth Fourier datum supplies each closed-slab trace weight directly
through the physical graph, including both endpoints. -/
theorem of_initial_orders (M : Model d Ω) (b : Bool) (B : H M →L[ℝ] H M →L[ℝ] H M) (W : Radius M)
    (readout : CriticalRadialContinuity.UniformGain M b B W) {T ν : ℝ} (hT : 0 < T)
    (hν : 0 < ν) (p : Slab M T) (sol : solves M b (-B) hT hν p)
    (u : ℝ → H M) (agree : EqOn (trace M hT p) u (Icc 0 T))
    (data : ∀ j : ℕ, MemLp (fun ξ => W.ρ ξ^j • modes p.1.1 ξ) 2 M.μ) :
    ∀ j, Uniform W j u 0 T := by
  intro j
  apply transport W _ agree
  cases j with
  | zero => exact base W (StokesEvaluation.trace_cont (scale M) hT p)
  | succ k => exact readout hT hν p sol k (data k)

theorem euclidean_slab (n : ℕ) : SlabUniform (FourierTrace.euclidean (n+2)) true
    (SpatialFlux.Euclidean.B n) (physical _ true) :=
  of_gains _ _ _ _ (CriticalGraphOrbit.euclidean n) (CriticalRadialContinuity.euclidean n)

theorem periodic_slab (n : ℕ) (hom : Bool) : SlabUniform (FourierTrace.periodic (n+2) hom) (!hom)
    (SpatialFlux.Periodic.B n hom) (physical _ (!hom)) :=
  of_gains _ _ _ _ (CriticalGraphOrbit.periodic n hom) (CriticalRadialContinuity.periodic n hom)

/-- All Euclidean physical radial orders are strongly continuous and uniformly bounded
on every compact positive-time interval of the original global small solution. -/
theorem euclidean (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalEuclidean.M n))
    (small : CriticalDomainBudget.euclideanD n * ‖Q (physical _ true) n a‖ < ν)
    {δ T : ℝ} (hd : 0 < δ) (hle : δ ≤ T) (j : ℕ) :
    Uniform (physical _ true) j (velocity _ true (SpatialFlux.Euclidean.B n) hν a) δ T := by
  have global := CriticalGlobal.euclidean n hν a small
  obtain ⟨x,hT,_,hx,agree,_,_⟩ := global.1 T (hd.trans_le hle)
  exact transport _ (euclidean_slab n hT hν x hx hd hle j) (agree.mono (Icc_subset_Icc_left hd.le))

/-- The canonical periodic small solution enjoys the identical positive-slab radial
control in its physical mean-zero Fourier chart. -/
theorem periodic (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalPeriodic.M n false))
    (small : CriticalDomainBudget.periodicD n * ‖Q (physical _ true) n a‖ < ν)
    {δ T : ℝ} (hd : 0 < δ) (hle : δ ≤ T) (j : ℕ) :
    Uniform (physical _ true) j (velocity _ true (SpatialFlux.Periodic.B n false) hν a) δ T := by
  have global := CriticalGlobal.periodic n hν a small
  obtain ⟨x,hT,_,hx,agree,_,_⟩ := global.1 T (hd.trans_le hle)
  exact transport _ (periodic_slab n false hT hν x hx hd hle j) (agree.mono (Icc_subset_Icc_left hd.le))

#print axioms euclidean
#print axioms periodic
end
end AttackOnStokes.Bridges.CriticalPositiveContinuity
