import Spine.Bridges.CriticalGraphCovariance
import Spine.Bridges.CriticalHighMoments

namespace AttackOnStokes.Bridges.CriticalGraphOrbit

open MeasureTheory Set Filter FourierTrace StokesSpectrum GraphData CriticalMetric CriticalSmoothingTrace
open scoped ENNReal Interval Topology ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1200000

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model d Ω) {b : Bool} {T ν c : ℝ}
variable (hT : 0 < T) (hν : 0 < ν) (emb : Bounded M b hT hν c) (hc : 0 ≤ c)
variable (B : H M →L[ℝ] H M →L[ℝ] H M) {W : Radius M} (D : Fin d → Direction W)

private theorem symm_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] E) (u : E) : NormalizedResponse.symmetrize B u u = B u u := by
  change (1/2:ℝ) • (B u u + B u u) = _
  module

private theorem symm_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →ₗᵢ[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E) (adv : ∀ u v, P (B u v) = B (P u) (P v)) (u v : E) :
    P (NormalizedResponse.symmetrize B u v) = NormalizedResponse.symmetrize B (P u) (P v) := by
  change P ((1/2:ℝ) • (B u v + B v u)) = (1/2:ℝ) • (B (P u) (P v) + B (P v) (P u))
  rw [P.map_smul,P.map_add,adv,adv]

private def asEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G R : E →L[ℝ] E) (laws : ∀ v, G (R v) = v ∧ R (G v) = v) : E ≃L[ℝ] E where
  toFun := G
  invFun := R
  map_add' := G.map_add
  map_smul' := G.map_smul
  left_inv v := (laws v).2
  right_inv v := (laws v).1
  continuous_toFun := G.continuous
  continuous_invFun := R.continuous

private abbrev K (S : H M →L[ℝ] H M →L[ℝ] H M) :=
  M4_2.signedDuhamel (ResponseCoordinates.coordinates (T:=T) M hν) (NormalizedResponse.force M emb hc S)

private def heat : H M →L[ℝ] Data M T :=
  (ResponseCoordinates.coordinates (T:=T) M hν).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (H M) (F M T))

private theorem inverse (S : H M →L[ℝ] H M →L[ℝ] H M) (sym : ∀ u v, S u v = S v u) (x : Data M T) :
    ∃ L : Data M T ≃L[ℝ] Data M T, ∀ v, L v = M4_2.differential (K M hT hν emb hc S) x v := by
  let G := M4_2.differential (K M hT hν emb hc S) x
  let R := NormalizedResponse.inv M emb hc S (D:=RetardedResponse.spatialNorm S) le_rfl x
  have laws (v : Data M T) : G (R v) = v ∧ R (G v) = v :=
    (DomainResponse.aggregate M emb hc S (D:=RetardedResponse.spatialNorm S) le_rfl
      (ContinuousLinearEquiv.refl ℝ _) sym).2.1.1 x v
  exact ⟨asEquiv G R laws,fun _ => rfl⟩

private theorem heat_phase (dir : Direction W) (h : ℝ) (a : H M) :
    CriticalPhaseAction.data M dir.q dir.meas dir.odd h T (heat M hν a) =
      heat M hν (CriticalPhaseAction.space M dir.q dir.meas dir.odd h a) := by
  change WithLp.toLp 2 (_,CriticalPhaseAction.time M _ _ _ h T ((Real.sqrt ν)⁻¹ • 0)) =
    WithLp.toLp 2 (_,(Real.sqrt ν)⁻¹ • 0)
  simp only [smul_zero,map_zero]
  rfl

private theorem at_hit (dir : Direction W) (S : H M →L[ℝ] H M →L[ℝ] H M) (sym : ∀ u v, S u v = S v u)
    (commute : CriticalGraphCovariance.Commutes M hT hν emb hc S dir) (a : H M) (x : Data M T)
    (hit : x-K M hT hν emb hc S x x = heat M hν a) (j : ℕ)
    (smooth : ContDiffAt ℝ j (fun h => CriticalPhaseAction.space M dir.q dir.meas dir.odd h a) 0) :
    ContDiffAt ℝ j (fun h => CriticalPhaseAction.data M dir.q dir.meas dir.odd h T x) 0 := by
  obtain ⟨L,hL⟩ := inverse M hT hν emb hc S sym x
  let act := fun h => CriticalPhaseAction.data M dir.q dir.meas dir.odd h T
  apply GraphTranslation.orbitRegularity (K M hT hν emb hc S) (heat M hν) x a hit L hL
    (fun h => act h) (fun h => CriticalPhaseAction.space M dir.q dir.meas dir.odd h)
    (CriticalPhaseAction.data_zero M _ _ _ _ _) (CriticalPhaseAction.space_zero M _ _ _ _)
    (CriticalPhaseAction.data_continuous M _ _ _ T x).continuousAt _ (fun h => heat_phase M hν dir h a) j smooth
  intro h
  exact (congrArg (fun y => act h x - y) (commute h x x).symm).trans ((act h).map_sub _ _).symm

private theorem symm_eq (p : CriticalEndpoint.Slab M T) (sol : CriticalEndpoint.solves M b (-B) hT hν p) :
    CriticalLocal.EquationOn M b ν (NormalizedResponse.symmetrize B) p (Icc 0 T) := by
  filter_upwards [(CriticalEndpoint.solves_iff M b (-B) hT hν p).mp sol] with t ht
  exact ht.trans (congrArg Neg.neg (symm_diag B _).symm)

private theorem symm_cov (dir : Direction W)
    (adv : ∀ h u v, CriticalPhaseAction.space M dir.q dir.meas dir.odd h (B u v) =
      B (CriticalPhaseAction.space M dir.q dir.meas dir.odd h u)
        (CriticalPhaseAction.space M dir.q dir.meas dir.odd h v)) :
    CriticalGraphCovariance.Commutes M hT hν emb hc (NormalizedResponse.symmetrize B) dir :=
  CriticalGraphCovariance.signed_phase M hT hν emb hc _ dir
    (fun h => symm_comm (CriticalPhaseAction.space M dir.q dir.meas dir.odd h) B (adv h))

private theorem witness (p : CriticalEndpoint.Slab M T) (sol : CriticalEndpoint.solves M b (-B) hT hν p) :
    ∃ x : Data M T, solve M b hT hν x = p ∧
      x - K M hT hν emb hc (NormalizedResponse.symmetrize B) x x = heat M hν p.1.1 := by
  have e := CriticalLocal.exists_data_graph (b:=b) M hT hν emb hc (NormalizedResponse.symmetrize B) p (symm_eq M hT hν B p sol)
  let C := ResponseCoordinates.coordinates (T:=T) M hν
  refine ⟨e.choose,e.choose_spec.1,?_⟩
  exact C.injective (e.choose_spec.2.trans (C.apply_symm_apply (p.1.1,0)).symm)

include emb hc

/-- At every solved native slab the graph orbit has all differentiability orders present in
the data orbit. The inverse used here is the bounded inverse at this particular NSE graph hit. -/
theorem regularity
    (adv : ∀ i h u v, CriticalPhaseAction.space M (D i).q (D i).meas (D i).odd h (B u v) =
      B (CriticalPhaseAction.space M (D i).q (D i).meas (D i).odd h u)
        (CriticalPhaseAction.space M (D i).q (D i).meas (D i).odd h v))
    (p : CriticalEndpoint.Slab M T) (sol : CriticalEndpoint.solves M b (-B) hT hν p) :
    ∃ x : Data M T, solve M b hT hν x = p ∧ ∀ i (j : ℕ),
      ContDiffAt ℝ j (fun h => CriticalPhaseAction.space M (D i).q (D i).meas (D i).odd h p.1.1) 0 →
      ContDiffAt ℝ j (fun h => CriticalPhaseAction.data M (D i).q (D i).meas (D i).odd h T x) 0 := by
  have e := witness (b:=b) M hT hν emb hc B p sol
  exact ⟨e.choose,e.choose_spec.1,fun i => at_hit M hT hν emb hc (D i) (NormalizedResponse.symmetrize B)
    (NormalizedResponse.symm B) (symm_cov M hT hν emb hc B (D i) (adv i)) p.1.1 e.choose e.choose_spec.2⟩

/-- A single restart with high radial moment of order j gains one full order on almost every
subsequent slice of the same solution, with no smallness condition on the higher moments. -/
theorem gain
    (radius : ∀ ξ, W.ρ ξ = Real.sqrt (∑ i, (D i).q ξ ^ 2))
    (adv : ∀ i h u v, CriticalPhaseAction.space M (D i).q (D i).meas (D i).odd h (B u v) =
      B (CriticalPhaseAction.space M (D i).q (D i).meas (D i).odd h u)
        (CriticalPhaseAction.space M (D i).q (D i).meas (D i).odd h v))
    (p : CriticalEndpoint.Slab M T) (sol : CriticalEndpoint.solves M b (-B) hT hν p)
    (j : ℕ) (hm : MemLp (fun ξ => W.ρ ξ ^ j • modes p.1.1 ξ) 2 M.μ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), MemLp (fun ξ => W.ρ ξ ^ (j+1) • modes
      (StokesEvaluation.trace (scale M) hT p t) ξ) 2 M.μ := by
  obtain ⟨x,hx,smooth⟩ := regularity M hT hν emb hc B D adv p sol
  have high := CriticalHighMoments.radial M b hT hν D radius x (j+1)
    (fun i => smooth i (j+1) (dataOrder (D i) p.1.1 j hm).contDiffAt)
    (fun i h => CriticalGraphCovariance.solve_high (b:=b) M hT hν
      (CriticalPhaseAction.space M (D i).q (D i).meas (D i).odd h).toContinuousLinearMap
      (CriticalPhaseAction.space_multiplier M _ _ _ h) x)
  exact hx ▸ high

omit emb hc

/-- On every solved slab, a high moment at the initial time yields the next high moment
almost everywhere on that slab. -/
def Gains (M : Model d Ω) (b : Bool) (B : H M →L[ℝ] H M →L[ℝ] H M) (W : Radius M) : Prop :=
  ∀ (T ν : ℝ) (hT : 0 < T) (hν : 0 < ν) (p : CriticalEndpoint.Slab M T),
    CriticalEndpoint.solves M b (-B) hT hν p → ∀ j : ℕ,
    MemLp (fun ξ => W.ρ ξ ^ j • modes p.1.1 ξ) 2 M.μ →
      ∀ᵐ t ∂volume.restrict (Icc 0 T), MemLp (fun ξ => W.ρ ξ ^ (j+1) • modes
        (StokesEvaluation.trace (scale M) hT p t) ξ) 2 M.μ

/-- Finite-horizon nonlinear gain for the actual Euclidean small-graph trajectory,
applied at any restart where the indicated single moment is finite. -/
theorem euclidean (n : ℕ) : Gains (FourierTrace.euclidean (n+2)) true (SpatialFlux.Euclidean.B n)
    (physical _ true) := by
  intro T ν hT hν p sol j hm
  apply gain _ hT hν (CriticalDuhamel.Euclidean.embedding n hT hν)
    (by unfold CriticalDuhamel.Euclidean.constant; positivity) (SpatialFlux.Euclidean.B n)
    euclideanDirection CriticalHighMoments.euclidean_radius _ p sol j hm
  exact fun i h u v => CriticalFluxPhase.euclidean n i h u v

/-- Finite-horizon nonlinear gain on the native mean-zero periodic lattice,
for either choice of Sobolev chart. -/
theorem periodic (n : ℕ) (hom : Bool) : Gains (FourierTrace.periodic (n+2) hom) (!hom)
    (SpatialFlux.Periodic.B n hom) (physical _ (!hom)) := by
  intro T ν hT hν p sol j hm
  apply gain _ hT hν (CriticalDuhamel.Periodic.embedding n hom hT hν)
    (by unfold CriticalDuhamel.Periodic.constant; positivity) (SpatialFlux.Periodic.B n hom)
    (periodicDirection hom) (CriticalHighMoments.periodic_radius hom) _ p sol j hm
  exact fun i h u v => CriticalFluxPhase.periodic n hom i h u v

#print axioms euclidean
#print axioms periodic

#print axioms regularity
#print axioms gain
end
end AttackOnStokes.Bridges.CriticalGraphOrbit
