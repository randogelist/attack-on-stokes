import Spine.Bridges.O6PeriodicModalEquation
import Spine.Bridges.PeriodicStokes
import Spine.Bridges.CriticalPhysical
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# O6: time-dependent periodic Galerkin graph lift

The existing finite tower is encoded at order s+1 in the native Hilbert
carrier. A finite-support norm identity establishes continuity of this
curve. The literal modal ODE is then integrated using bounded coefficient
readouts. This proves membership in the original weak Stokes graph and
the projected nonlinear equation, retaining the actual projected trace.

No global unprojected solution or fixed-law nonlinear probability
bound is assumed. The subsequent identification of the physical
midpoint integral with the graph action is a separate readout lemma.
This is source preparation, not a native compiler receipt.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AttackOnStokes.Bridges.O6PeriodicGraphLift

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open scoped ENNReal Topology Interval InnerProductSpace BigOperators
open O6PeriodicCutoffCalibration O6PeriodicModalEquation O6ProjectedResponse
open AttackOnStokes
noncomputable section

variable (q : ℕ) (hom : Bool)
local notation "G" => FourierTrace.periodic (q+2) hom
local notation "s" => ((q:ℝ)/2)

abbrev point (k : FourierTrace.Lattice (q+2)) :
    H G →L[ℝ] Velocity (q+2) := PeriodicGraph.point hom k

/-- Bounded physical coefficient readout at any fixed real order and
nonzero lattice mode. -/
def modeRead (r : ℝ) (k : FourierTrace.Lattice (q+2)) :
    H G →L[ℝ] Velocity (q+2) :=
  G.m k^(-r/2) • point q hom k

theorem modeRead_apply (r : ℝ) (k : FourierTrace.Lattice (q+2)) (u : H G) :
    modeRead q hom r k u = coefficients G r u k := rfl

theorem mode_ext (r : ℝ) {u v : H G}
    (h : ∀ k : FourierTrace.Lattice (q+2),
      modeRead q hom r k u = modeRead q hom r k v) : u=v := by
  apply Subtype.ext
  apply Lp.ext
  apply Measure.ae_count_iff.mpr
  intro k
  have he := h k
  change G.m k^(-r/2) • u.val k = G.m k^(-r/2) • v.val k at he
  exact smul_right_injective (M:=Velocity (q+2))
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le (G.one_le k)) _).ne' he

theorem lower_read (r : ℝ) (k : FourierTrace.Lattice (q+2)) (u : H G) :
    modeRead q hom r k (J G u) = modeRead q hom (r+1) k u :=
  Measure.ae_count_iff.mp (adjacent_coefficients G r u) k

/-- Finite support is an actual norm formula, not just coordinatewise
convergence in an infinite-dimensional Hilbert space. -/
theorem finite_norm_sq (E : Finset (FourierTrace.Lattice (q+2))) (u : H G)
    (support : ∀ k ∉ E, point q hom k u=0) :
    ‖u‖^2 = ∑ k ∈ E, ‖point q hom k u‖^2 := by
  change ‖u.val‖^2 = _
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]
  have hi := (Lp.memLp u.val).integrable_norm_pow (p:=2) (by decide)
  change Integrable (fun k : FourierTrace.Lattice (q+2) => ‖u.val k‖^2)
    Measure.count at hi
  rw [integral_countable hi]
  simp only [Measure.real_def,Measure.count_singleton,ENNReal.toReal_one,one_smul]
  apply tsum_eq_sum
  intro k hk
  change ‖point q hom k u‖^2=0
  rw [support k hk]
  simp

/-- A common finite support upgrades continuity of the actual modes
to Hilbert-norm continuity of the same curve. -/
theorem continuousOn_of_finite_modes (E : Finset (FourierTrace.Lattice (q+2)))
    (f : ℝ → H G) (I : Set ℝ)
    (support : ∀ t ∈ I, ∀ k ∉ E, point q hom k (f t)=0)
    (cont : ∀ k ∈ E, ContinuousOn (fun t => point q hom k (f t)) I) :
    ContinuousOn f I := by
  intro t ht
  have eq (z : ℝ) (hz : z ∈ I) :
      ‖f z-f t‖^2 =
        ∑ k ∈ E, ‖point q hom k (f z)-point q hom k (f t)‖^2 := by
    rw [finite_norm_sq q hom E (f z-f t) (fun k hk => by
      rw [map_sub,support z hz k hk,support t ht k hk,sub_zero])]
    simp only [map_sub]
  have hc : ContinuousOn
      (fun z => ∑ k ∈ E, ‖point q hom k (f z)-point q hom k (f t)‖^2) I := by
    apply continuousOn_finsetSum
    intro k hk
    exact ((cont k hk).sub continuousOn_const).norm.pow 2
  have hz : Tendsto (fun z => ‖f z-f t‖^2) (𝓝[I] t) (𝓝 0) := by
    have H := hc t ht
    have H' : Tendsto
        (fun z => ∑ k ∈ E, ‖point q hom k (f z)-point q hom k (f t)‖^2)
        (𝓝[I] t) (𝓝 0) := by
      simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0),
        Finset.sum_const_zero] using H
    exact H'.congr' (self_mem_nhdsWithin.mono (fun z hz => (eq z hz).symm))
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [dist_eq_norm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hz.sqrt

section Tower
variable {ν : ℝ} {a : ModifiedNSE.Coeff (q+2)}
variable (g : ModifiedNSE.PeriodicGalerkinTower ν a) (N : ℕ)

theorem high_read (t : ℝ) (ht : 0 ≤ t) (k : FourierTrace.Lattice (q+2)) :
    modeRead q hom (s+1) k (towerHigh q hom g N t) = vec (g.coeff N t) k.val := by
  rw [modeRead_apply,← CriticalPeriodic.raw_sub,towerHigh_readout q hom g N ht]

theorem high_point (t : ℝ) (ht : 0 ≤ t) (k : FourierTrace.Lattice (q+2)) :
    point q hom k (towerHigh q hom g N t) =
      G.m k^((s+1)/2) • vec (g.coeff N t) k.val := by
  have e := high_read q hom g N t ht k
  change G.m k^(-(s+1)/2) • point q hom k (towerHigh q hom g N t) = _ at e
  have H := congrArg (fun z : Velocity (q+2) => G.m k^((s+1)/2) • z) e
  rw [smul_smul,← Real.rpow_add (zero_lt_one.trans_le (G.one_le k)),
    show (s+1)/2 + -(s+1)/2 = 0 by ring,Real.rpow_zero,one_smul] at H
  exact H

theorem high_continuous : ContinuousOn (towerHigh q hom g N) (Ici 0) := by
  classical
  let S : Set (FourierTrace.Lattice (q+2)) :=
    {k | k.val ∈ ModifiedNSE.unitModes (q+2) N}
  have hf : S.Finite := Set.Finite.of_injOn (f:=Subtype.val)
    (t:=(ModifiedNSE.unitModes (q+2) N : Set (ModifiedNSE.Mode (q+2))))
    (fun _ hk => hk) Subtype.val_injective.injOn
    (ModifiedNSE.unitModes (q+2) N).finite_toSet
  apply continuousOn_of_finite_modes q hom hf.toFinset
  · intro t ht k hk
    rw [high_point q hom g N t ht]
    have hn : k.val ∉ ModifiedNSE.unitModes (q+2) N :=
      fun h => hk (hf.mem_toFinset.mpr h)
    have hz : vec (g.coeff N t) k.val=0 := by
      apply PiLp.ext
      intro i
      simp [vec,g.support N t ht k.val hn i]
    rw [hz,smul_zero]
  · intro k hk
    have hm : k.val ∈ ModifiedNSE.unitModes (q+2) N := hf.mem_toFinset.mp hk
    have h : ContinuousOn (fun t => vec (g.coeff N t) k.val) (Ici 0) := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin (q+2) => ℂ)).comp_continuousOn
      apply continuousOn_pi.mpr
      intro i t ht
      exact (g.equation N t ht k.val hm i).continuousWithinAt
    apply (h.const_smul (G.m k^((s+1)/2))).congr
    intro t ht
    exact high_point q hom g N t ht k

/-- Lower-order native derivative of the same cutoff velocity. -/
def towerRate (t : ℝ) : H G :=
  (-ν) • D G (!hom) (towerHigh q hom g N t) -
    StokesSpectrum.P G (bandIndex hom N)
      (CriticalPeriodic.adv q hom (towerHigh q hom g N t))

theorem rate_continuous : ContinuousOn (towerRate q hom g N) (Ici 0) := by
  have hc : Continuous (fun u : H G =>
      (-ν) • D G (!hom) u -
      StokesSpectrum.P G (bandIndex hom N) (CriticalPeriodic.adv q hom u)) := by
    unfold CriticalPeriodic.adv
    fun_prop
  exact hc.comp_continuousOn (high_continuous q hom g N)

theorem wave_eq (k : FourierTrace.Lattice (q+2)) :
    StokesSpectrum.wave G (!hom) k = latticeEigen k := by
  change ((if hom then 0 else 1)+latticeEigen k) - (if !hom then 1 else 0) = _
  cases hom <;> simp <;> ring

/-- Every mode of the actual lower-order derivative, including modes
outside the cutoff, is the native projected modal right hand side. -/
theorem rate_read (t : ℝ) (ht : 0 ≤ t) (k : FourierTrace.Lattice (q+2)) :
    modeRead q hom (s-1) k (towerRate q hom g N t) =
      (-ν*latticeEigen k) • vec (g.coeff N t) k.val -
      coefficients G (s-1)
        (StokesSpectrum.P G (bandIndex hom N)
          (CriticalPeriodic.adv q hom (towerHigh q hom g N t))) k := by
  unfold towerRate
  rw [map_sub,map_smul,modeRead_apply,modeRead_apply]
  have hd := Measure.ae_count_iff.mp
    (CriticalPhysical.viscous_raw G (!hom) s (towerHigh q hom g N t)) k
  have hm := Measure.ae_count_iff.mp
    (SpectralInterpolation.read_middle G s (towerHigh q hom g N t)) k
  rw [hd,hm,wave_eq q hom]
  have hu := high_read q hom g N t ht k
  rw [modeRead_apply] at hu
  rw [hu,smul_smul]

/-- Integrate each scalar component of J² high in the lower Hilbert
coordinate. This only uses the modal ODE on positive times. -/
theorem lower_derivative (k : FourierTrace.Lattice (q+2)) (i : Fin (q+2))
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun z => (modeRead q hom (s-1) k (J G (J G (towerHigh q hom g N z)))) i)
      ((modeRead q hom (s-1) k (towerRate q hom g N t)) i) (Ici 0) t := by
  have same (z : ℝ) (hz : z ∈ Ici (0:ℝ)) :
      (modeRead q hom (s-1) k (J G (J G (towerHigh q hom g N z)))) i =
      g.coeff N z k.val i := by
    rw [lower_read,lower_read,show s-1+1+1=s+1 by ring,
      high_read q hom g N z hz]
    rfl
  by_cases hk : k.val ∈ ModifiedNSE.unitModes (q+2) N
  · have h := tower_native_modal_equation q hom g N ht k hk i
    rw [rate_read q hom g N t ht k,PiLp.sub_apply,PiLp.smul_apply]
    change HasDerivWithinAt _
      (((-ν*latticeEigen k:ℝ):ℂ)*g.coeff N t k.val i - _) _ _
    rw [show (-ν*latticeEigen k:ℝ) = -(ν*latticeEigen k) by ring,Complex.ofReal_neg]
    apply h.congr_of_mem _ ht
    exact same
  · have hz : (modeRead q hom (s-1) k (towerRate q hom g N t)) i=0 := by
      rw [rate_read q hom g N t ht k,PiLp.sub_apply,PiLp.smul_apply]
      rw [native_projected_adv_coeff q hom _ N (g.coeff N t)
        (towerHigh_readout q hom g N ht) (g.support N t ht)
        (g.solenoidal N t ht) k i,if_neg hk]
      change (-ν*latticeEigen k) • g.coeff N t k.val i - 0 = 0
      rw [g.support N t ht k.val hk i,smul_zero,sub_zero]
    rw [hz]
    apply (hasDerivAt_const t (0:ℂ)).hasDerivWithinAt.congr_of_mem _ ht
    intro z hz
    exact (same z hz).trans (g.support N z hz k.val hk i)

/-- The literal Hilbert primitive identity, obtained by scalar FTC
and the injectivity of the family of nonzero lattice readouts. -/
theorem tower_primitive (t : ℝ) (ht : 0 ≤ t) :
    J G (J G (towerHigh q hom g N t)) =
      J G (J G (towerHigh q hom g N 0)) +
      ∫ z in 0..t, towerRate q hom g N z := by
  apply mode_ext q hom (s-1)
  intro k
  apply PiLp.ext
  intro i
  let L : H G →L[ℝ] ℂ :=
    ((PiLp.proj 2 (fun _ : Fin (q+2) => ℂ) i).restrictScalars ℝ).comp
      (modeRead q hom (s-1) k)
  have hc := (high_continuous q hom g N).mono
    (show Icc (0:ℝ) t ⊆ Ici 0 from fun _ hz => hz.1)
  have hr := (rate_continuous q hom g N).mono
    (show Icc (0:ℝ) t ⊆ Ici 0 from fun _ hz => hz.1)
  have hL : ContinuousOn (fun z => L (J G (J G (towerHigh q hom g N z)))) (Icc 0 t) :=
    L.continuous.comp_continuousOn ((J G).continuous.comp_continuousOn
      ((J G).continuous.comp_continuousOn hc))
  have hi := hr.intervalIntegrable_of_Icc ht
  have hLi := (L.continuous.comp_continuousOn hr).intervalIntegrable_of_Icc ht
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hL
    (fun z hz => (lower_derivative q hom g N k i z hz.1.le).hasDerivAt
      (Ici_mem_nhds hz.1)) hLi
  rw [L.intervalIntegral_comp_comm hi] at h
  change L (J G (J G (towerHigh q hom g N t))) =
    L (J G (J G (towerHigh q hom g N 0)) + ∫ z in 0..t, towerRate q hom g N z)
  rw [map_add,h]
  abel

theorem trace_initial (x : H G)
    (initial : ∀ k : FourierTrace.Lattice (q+2), modeRead q hom s k x=vec a k.val) :
    J G (towerHigh q hom g N 0) = StokesSpectrum.P G (bandIndex hom N) x := by
  apply mode_ext q hom s
  intro k
  rw [lower_read,high_read q hom g N 0 le_rfl]
  have h := Measure.ae_count_iff.mp
    (multiplier_ae G (FourierTrace.cut G (bandIndex hom N)) x) k
  change vec (g.coeff N 0) k.val =
    G.m k^(-s/2) • (StokesSpectrum.P G (bandIndex hom N) x).val k
  rw [h,smul_comm]
  change _ = _ • modeRead q hom s k x
  rw [initial]
  simp only [FourierTrace.cut,bandIndex_exact]
  apply PiLp.ext
  intro i
  rw [g.initial N k.val i]
  split_ifs <;> simp [vec]

/-- Construct the native time graph directly from the actual tower.
Its first coordinate is the original projected datum, not a
freely selected initial value. -/
theorem tower_graph_exists {T : ℝ} (hT : 0 < T) (x : H G)
    (initial : ∀ k : FourierTrace.Lattice (q+2), modeRead q hom s k x=vec a k.val) :
    ∃ z : CriticalEndpoint.Slab G T,
      z.val.1=StokesSpectrum.P G (bandIndex hom N) x ∧
      (z.val.2.1 : ℝ → H G) =ᵐ[volume.restrict (Icc 0 T)] towerHigh q hom g N ∧
      (z.val.2.2 : ℝ → H G) =ᵐ[volume.restrict (Icc 0 T)] towerRate q hom g N := by
  let μ := volume.restrict (Icc (0:ℝ) T)
  have sub : Icc (0:ℝ) T ⊆ Ici 0 := fun _ h => h.1
  have hu := (high_continuous q hom g N).mono sub
  have hv := (rate_continuous q hom g N).mono sub
  have hm (f : ℝ → H G) (h : ContinuousOn f (Icc 0 T)) : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq_norm (h.aestronglyMeasurable measurableSet_Icc)).mpr
      ((h.norm.pow 2).integrableOn_compact isCompact_Icc)
  let U := (hm _ hu).toLp (towerHigh q hom g N)
  let V := (hm _ hv).toLp (towerRate q hom g N)
  have hU : (U : ℝ → H G) =ᵐ[μ] towerHigh q hom g N := (hm _ hu).coeFn_toLp
  have hV : (V : ℝ → H G) =ᵐ[μ] towerRate q hom g N := (hm _ hv).coeFn_toLp
  let aN := StokesSpectrum.P G (bandIndex hom N) x
  have hin : (aN,U,V) ∈ StokesGraph.trajectories (J G) T := by
    rw [StokesGraph.mem_iff_primitive hT]
    filter_upwards [hU,ae_restrict_mem measurableSet_Icc] with t he ht
    change J G (J G (U t)) = J G aN + ∫ z in 0..t, V z
    rw [he,tower_primitive q hom g N t ht.1,trace_initial q hom g N x initial]
    congr 1
    apply intervalIntegral.integral_congr_ae
    have h := ae_imp_of_ae_restrict hV
    filter_upwards [h] with z hz hzI
    rw [uIoc_of_le ht.1] at hzI
    exact (hz ⟨hzI.1.le,hzI.2.trans ht.2⟩).symm
  exact ⟨⟨(aN,U,V),hin⟩,rfl,hU,hV⟩

end Tower

section Hit

open GraphData

/-- Symmetrization changes no diagonal of the native convection. -/
theorem convection_diagonal (u : H G) :
    CriticalDuhamel.Periodic.convection q hom u u =
      SpatialFlux.Periodic.B q hom u u := by
  unfold CriticalDuhamel.Periodic.convection NormalizedResponse.symmetrize
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.flip_apply]
  module

variable {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)

/-- Read the native slab in the original normalized initial/forcing
coordinates, including the viscosity factor. -/
def slabData (z : CriticalEndpoint.Slab G T) : Data G T :=
  (ResponseCoordinates.coordinates G hν).symm
    (graphEquiv G (!hom) hT hν z)

theorem solve_slabData (z : CriticalEndpoint.Slab G T) :
    GraphData.solve G (!hom) hT hν (slabData q hom hT hν z)=z := by
  apply (graphEquiv G (!hom) hT hν).injective
  rw [GraphData.data_eq]
  change ResponseCoordinates.coordinates G hν (slabData q hom hT hν z) = _
  exact (ResponseCoordinates.coordinates G hν).apply_symm_apply _

/-- Any solution of the registered signed Stokes equation is an exact
hit of the native normalized nonlinear graph, with its own trace. -/
theorem hit_of_solved_slab
    {c : ℝ} (emb : Bounded G (!hom) hT hν c) (hc : 0 ≤ c)
    (B : H G →L[ℝ] H G →L[ℝ] H G)
    (z : CriticalEndpoint.Slab G T)
    (sol : CriticalEndpoint.solves G (!hom) (-B) hT hν z) :
    criticalDuhamelGraph (quadratic G emb hc B) (slabData q hom hT hν z) =
      (ResponseCoordinates.coordinates G hν).symm (z.val.1,0) := by
  let C := ResponseCoordinates.coordinates (T:=T) G hν
  let x := slabData q hom hT hν z
  let F := NormalizedResponse.force G emb hc B x x
  have hx : C x = graphEquiv G (!hom) hT hν z := C.apply_symm_apply _
  have hs := solve_slabData q hom hT hν z
  have hf : (graphEquiv G (!hom) hT hν z).2 + F = 0 := by
    apply Lp.ext
    filter_upwards [sol,NormalizedResponse.force_ae G emb hc B x x,
      Lp.coeFn_add (graphEquiv G (!hom) hT hν z).2 F,
      Lp.coeFn_zero (E:=H G) (p:=2) (μ:=volume.restrict (Icc 0 T))]
      with t hsol hforce hadd hz
    change ((graphEquiv G (!hom) hT hν z).2 + F) t = (0 : StokesSpectrum.F G T) t
    rw [hadd,hz]
    change (graphEquiv G (!hom) hT hν z).2 t + F t = 0
    rw [hsol]
    change (-B) (CriticalEndpoint.mid G z t) (CriticalEndpoint.mid G z t) + F t = 0
    change F t = B (GraphData.mid G (b:=!hom) (hT:=hT) (hν:=hν) x t)
      (GraphData.mid G (b:=!hom) (hT:=hT) (hν:=hν) x t) at hforce
    rw [hforce]
    unfold GraphData.mid
    rw [show GraphData.solve G (!hom) hT hν x=z from hs]
    simp [ContinuousLinearMap.neg_apply]
  apply C.injective
  change C (x-quadratic G emb hc B x x)=C (C.symm (z.val.1,0))
  rw [map_sub,C.apply_symm_apply,hx]
  change graphEquiv G (!hom) hT hν z -
    C (M4_2.signedDuhamel C (NormalizedResponse.force G emb hc B) x x) = _
  rw [M4_2.signedDuhamel_forcing]
  apply Prod.ext
  · simp [graphEquiv_apply]
  · change (graphEquiv G (!hom) hT hν z).2 - (-F) = 0
    rw [sub_neg_eq_add,hf]

variable {a : ModifiedNSE.Coeff (q+2)}
variable (g : ModifiedNSE.PeriodicGalerkinTower ν a) (N : ℕ)

/-- The time-dependent lift solves the actual projected signed equation
with the same cutoff and the same original projected datum. -/
theorem tower_graph_solved (x : H G)
    (initial : ∀ k : FourierTrace.Lattice (q+2), modeRead q hom s k x=vec a k.val) :
    ∃ z : CriticalEndpoint.Slab G T,
      z.val.1=StokesSpectrum.P G (bandIndex hom N) x ∧
      (z.val.2.1 : ℝ → H G) =ᵐ[volume.restrict (Icc 0 T)] towerHigh q hom g N ∧
      CriticalEndpoint.solves G (!hom)
        (-(projectB (StokesSpectrum.P G (bandIndex hom N))
          (CriticalDuhamel.Periodic.convection q hom))) hT hν z := by
  obtain ⟨z,hi,hu,hv⟩ := tower_graph_exists q hom g N hT x initial
  refine ⟨z,hi,hu,?_⟩
  apply (CriticalEndpoint.solves_iff G (!hom) _ hT hν z).mpr
  filter_upwards [hu,hv] with t he hd
  unfold CriticalEndpoint.fieldEquation
  rw [he,hd]
  unfold towerRate CriticalPeriodic.adv
  simp only [ContinuousLinearMap.neg_apply,projectB_apply,convection_diagonal]
  module

/-- Exact projected nonlinear hit for every horizon of the old
finite Galerkin tower. It is not necessary to assume the time-graph
hit as a separate condition. Its high field is the encoded tower. -/
theorem tower_normalized_hit
    {c : ℝ} (emb : Bounded G (!hom) hT hν c) (hc : 0 ≤ c)
    (x : H G)
    (initial : ∀ k : FourierTrace.Lattice (q+2), modeRead q hom s k x=vec a k.val) :
    ∃ u : Data G T,
      criticalDuhamelGraph
        (quadratic G emb hc
          (projectB (StokesSpectrum.P G (bandIndex hom N))
            (CriticalDuhamel.Periodic.convection q hom))) u =
        (ResponseCoordinates.coordinates G hν).symm
          (StokesSpectrum.P G (bandIndex hom N) x,0) ∧
      ((GraphData.solve G (!hom) hT hν u).val.2.1 : ℝ → H G)
        =ᵐ[volume.restrict (Icc 0 T)] towerHigh q hom g N := by
  obtain ⟨z,hi,hu,sol⟩ := tower_graph_solved q hom hT hν g N x initial
  refine ⟨slabData q hom hT hν z,?_,?_⟩
  · have h := hit_of_solved_slab q hom hT hν emb hc _ z sol
    rw [hi] at h
    exact h
  · rw [solve_slabData]
    exact hu

end Hit

#check @tower_normalized_hit
#check @tower_graph_solved
#check @high_continuous
#check @tower_primitive
#check @trace_initial
#check @tower_graph_exists

end
end AttackOnStokes.Bridges.O6PeriodicGraphLift
