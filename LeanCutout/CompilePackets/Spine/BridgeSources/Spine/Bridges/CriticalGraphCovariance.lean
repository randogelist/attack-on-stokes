import Spine.Bridges.CriticalPhaseAction
import Spine.Bridges.CriticalFluxPhase
import Spine.Bridges.CriticalGlobal
import Spine.Bridges.GraphTranslation

namespace AttackOnStokes.Bridges.CriticalGraphCovariance

open MeasureTheory Set Filter FourierTrace StokesSpectrum GraphData
open scoped ENNReal Interval Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1400000

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model d Ω)
variable {b : Bool} {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)

/-- Apply the same spatial operator to the trace and forcing coordinates. -/
def data (P : H M →L[ℝ] H M) (x : Data M T) : Data M T :=
  WithLp.toLp 2 (P x.fst, P.compLp x.snd)

private theorem map_mem {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {T : ℝ} (hT : 0 < T) (P J : V →L[ℝ] V) (comm : ∀ w, P (J w) = J (P w))
    (x : StokesGraph.trajectories J T) :
    (P x.1.1,P.compLp x.1.2.1,P.compLp x.1.2.2) ∈ StokesGraph.trajectories J T := by
  apply (StokesGraph.mem_iff_primitive hT J _ _ _).mpr
  have eq := (StokesGraph.mem_iff_primitive hT J _ _ _).mp x.2
  filter_upwards [eq,P.coeFn_compLp x.1.2.1,ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=T))]
    with t ht hu htmem
  have whole : IntegrableOn (fun r => x.1.2.2 r) (Icc 0 T) volume := (Lp.memLp x.1.2.2).integrable (by norm_num)
  have hi : IntervalIntegrable (fun r => x.1.2.2 r) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htmem.1).mpr
      (whole.mono_set (Icc_subset_Icc_right htmem.2))
  have integralEq : P (∫ r in 0..t, x.1.2.2 r) = ∫ r in 0..t, (P.compLp x.1.2.2) r := by
    refine (P.intervalIntegral_comp_comm hi).symm.trans ?_
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le htmem.1]
    have ae : (P.compLp x.1.2.2 : ℝ → V) =ᵐ[volume.restrict (Ioc 0 t)] fun r => P (x.1.2.2 r) :=
      ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right htmem.2)) le_rfl)
        (P.coeFn_compLp x.1.2.2)
    exact ae.symm
  calc
    J (J ((P.compLp x.1.2.1) t)) = J (J (P (x.1.2.1 t))) := congrArg (fun w => J (J w)) hu
    _ = P (J (J (x.1.2.1 t))) := (congrArg J (comm _).symm).trans (comm _).symm
    _ = P (J x.1.1 + ∫ r in 0..t, x.1.2.2 r) := congrArg P ht
    _ = J (P x.1.1) + ∫ r in 0..t, (P.compLp x.1.2.2) r :=
      (P.map_add _ _).trans (congrArg₂ (·+·) (comm _) integralEq)

private theorem comm_time (P C : H M →L[ℝ] H M) (comm : ∀ w, P (C w) = C (P w)) (v : F M T) :
    C.compLp (P.compLp v) = P.compLp (C.compLp v) := by
  apply Lp.ext
  filter_upwards [C.coeFn_compLp (P.compLp v),P.coeFn_compLp (C.compLp v),P.coeFn_compLp v,C.coeFn_compLp v]
    with t h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,comm]

/-- Covariance of the high channel of the actual Stokes inverse. -/
theorem solve_high (P : H M →L[ℝ] H M)
    (comm : ∀ (s : Symbol M) (w : H M), P (multiplier M s w) = multiplier M s (P w)) (x : Data M T) :
    (solve M b hT hν (data M P x)).1.2.1 = P.compLp (solve M b hT hν x).1.2.1 := by
  let y := solve M b hT hν x
  let z : GraphInterpolation.slab M T :=
    ⟨(P y.1.1,P.compLp y.1.2.1,P.compLp y.1.2.2),map_mem hT P (J M) (comm _) y⟩
  have ec : (y.1.1,y.1.2.2 + ν • (D M b).compLp y.1.2.1) = (x.fst,Real.sqrt ν • x.snd) :=
    data_eq M b hT hν x
  have es : solve M b hT hν (data M P x) = z := by
    apply (graphEquiv M b hT hν).injective
    refine (data_eq M b hT hν (data M P x)).trans (Eq.trans ?_ (graphEquiv_apply M b hT hν z).symm)
    apply Prod.ext
    · exact (congrArg P (congrArg Prod.fst ec)).symm
    · change Real.sqrt ν • P.compLp x.snd = P.compLp y.1.2.2 + ν • (D M b).compLp (P.compLp y.1.2.1)
      let L := P.compLpL 2 (volume.restrict (Icc 0 T))
      calc
        Real.sqrt ν • P.compLp x.snd = L (Real.sqrt ν • x.snd) := (L.map_smul _ _).symm
        _ = L (y.1.2.2 + ν • (D M b).compLp y.1.2.1) := congrArg L (congrArg Prod.snd ec).symm
        _ = P.compLp y.1.2.2 + ν • (D M b).compLp (P.compLp y.1.2.1) :=
          (L.map_add _ _).trans (congrArg₂ (·+·) rfl ((L.map_smul _ _).trans
            (congrArg (ν • ·) (comm_time M P (D M b) (comm _) y.1.2.1).symm)))
  exact congrArg (fun w : GraphInterpolation.slab M T => w.1.2.1) es

/-- The order-half readout used in the NSE tensor has the same spatial covariance. -/
theorem mid_ae (P : H M →L[ℝ] H M)
    (comm : ∀ (s : Symbol M) (w : H M), P (multiplier M s w) = multiplier M s (P w)) (x : Data M T) :
    mid M (b:=b) (hT:=hT) (hν:=hν) (data M P x) =ᵐ[volume.restrict (Icc 0 T)]
      fun t => P (mid M (b:=b) (hT:=hT) (hν:=hν) x t) := by
  let y := (solve M b hT hν x).1.2.1
  have he := solve_high (b:=b) M hT hν P comm x
  filter_upwards [P.coeFn_compLp y] with t ht
  exact (congrArg (fun z : F M T => SpectralInterpolation.middle M (z t)) he).trans
    ((congrArg (SpectralInterpolation.middle M) ht).trans (comm _ _).symm)

variable {c : ℝ} (emb : Bounded M b hT hν c) (hc : 0 ≤ c)
variable (B : H M →L[ℝ] H M →L[ℝ] H M)

/-- Covariance of the nonlinear projected forcing in its native time-space L² channel. -/
theorem force (P : H M →L[ℝ] H M)
    (comm : ∀ (s : Symbol M) (w : H M), P (multiplier M s w) = multiplier M s (P w))
    (adv : ∀ u v, P (B u v) = B (P u) (P v)) (u v : Data M T) :
    NormalizedResponse.force M emb hc B (data M P u) (data M P v) =
      P.compLp (NormalizedResponse.force M emb hc B u v) := by
  apply Lp.ext
  filter_upwards [NormalizedResponse.force_ae M emb hc B (data M P u) (data M P v),
    NormalizedResponse.force_ae M emb hc B u v,P.coeFn_compLp (NormalizedResponse.force M emb hc B u v),
    mid_ae M hT hν P comm u,mid_ae M hT hν P comm v] with t h₁ h₂ h₃ h₄ h₅
  exact h₁.trans ((congrArg₂ (fun v w => B v w) h₄ h₅).trans
    ((adv _ _).symm.trans ((congrArg P h₂.symm).trans h₃.symm)))

/-- The nonlinear signed Duhamel map on a finite slab commutes with every spatial operator
preserving both its Fourier multipliers and the native advection. -/
theorem signed (P : H M →L[ℝ] H M)
    (comm : ∀ (s : Symbol M) (w : H M), P (multiplier M s w) = multiplier M s (P w))
    (adv : ∀ u v, P (B u v) = B (P u) (P v)) (u v : Data M T) :
    let K := M4_2.signedDuhamel (ResponseCoordinates.coordinates M hν) (NormalizedResponse.force M emb hc B)
    data M P (K u v) = K (data M P u) (data M P v) := by
  let C := ResponseCoordinates.coordinates (T:=T) M hν
  let F := NormalizedResponse.force M emb hc B
  let K := M4_2.signedDuhamel C F
  have k (x y : Data M T) : K x y = C.symm (0,-F x y) :=
    C.injective ((M4_2.signedDuhamel_forcing C F x y).trans (C.apply_symm_apply _).symm)
  refine (congrArg (data M P) (k u v)).trans (Eq.trans ?_ (k _ _).symm)
  let L := P.compLpL 2 (volume.restrict (Icc 0 T))
  apply congrArg (WithLp.toLp 2)
  apply Prod.ext
  · exact P.map_zero
  · change L ((Real.sqrt ν)⁻¹ • (-F u v)) = (Real.sqrt ν)⁻¹ • (-F (data M P u) (data M P v))
    refine (L.map_smul _ _).trans (congrArg ((Real.sqrt ν)⁻¹ • ·) ?_)
    exact (L.map_neg _).trans (congrArg Neg.neg ((force M hT hν emb hc B P comm adv u v).symm))

/-- Translation covariance for the signed quadratic response in the native graph coordinates. -/
def Commutes {W : CriticalMetric.Radius M} (dir : CriticalSmoothingTrace.Direction W) : Prop :=
  let K := M4_2.signedDuhamel (ResponseCoordinates.coordinates M hν) (NormalizedResponse.force M emb hc B)
  ∀ h (u v : Data M T), CriticalPhaseAction.data M dir.q dir.meas dir.odd h T (K u v) =
    K (CriticalPhaseAction.data M dir.q dir.meas dir.odd h T u) (CriticalPhaseAction.data M dir.q dir.meas dir.odd h T v)

theorem signed_phase {W : CriticalMetric.Radius M} (dir : CriticalSmoothingTrace.Direction W)
    (adv : ∀ h u v, GraphPhaseRegularity.translate M dir.q dir.meas dir.odd (B u v) h =
      B (GraphPhaseRegularity.translate M dir.q dir.meas dir.odd u h) (GraphPhaseRegularity.translate M dir.q dir.meas dir.odd v h)) :
    Commutes M hT hν emb hc B dir := by
  intro h u v
  exact signed M hT hν emb hc B (CriticalPhaseAction.space M dir.q dir.meas dir.odd h).toContinuousLinearMap
    (CriticalPhaseAction.space_multiplier M dir.q dir.meas dir.odd h) (adv h) u v

theorem euclidean (n : ℕ) {c : ℝ}
    (emb : Bounded (FourierTrace.euclidean (n+2)) true hT hν c) (hc : 0 ≤ c) (i : Fin (n+2)) :
    Commutes _ hT hν emb hc (SpatialFlux.Euclidean.B n) (CriticalSmoothingTrace.euclideanDirection i) :=
  signed_phase _ hT hν emb hc _ _ (CriticalFluxPhase.euclidean n i)

theorem periodic (n : ℕ) (hom : Bool) {c : ℝ}
    (emb : Bounded (FourierTrace.periodic (n+2) hom) (!hom) hT hν c) (hc : 0 ≤ c) (i : Fin (n+2)) :
    Commutes _ hT hν emb hc (SpatialFlux.Periodic.B n hom) (CriticalSmoothingTrace.periodicDirection hom i) :=
  signed_phase _ hT hν emb hc _ _ (CriticalFluxPhase.periodic n hom i)

#print axioms euclidean
#print axioms periodic

#print axioms solve_high
#print axioms signed

end
end AttackOnStokes.Bridges.CriticalGraphCovariance
