import Spine.Bridges.StokesJoin
import Spine.Bridges.StokesCausality
import Spine.Bridges.CriticalDuhamel

namespace AttackOnStokes.Bridges.CriticalEndpoint
open MeasureTheory Set Filter FourierTrace StokesSpectrum
open scoped ENNReal Interval Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
local instance : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  apply (ENNReal.toReal_eq_toReal_iff' (by norm_num) (by norm_num)).mp
  rw [ENNReal.toReal_add (by norm_num) (by norm_num)]
  norm_num⟩

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model d Ω) (b : Bool)
abbrev Slab (T : ℝ) := StokesGraph.trajectories (J M) T
abbrev trace {T : ℝ} (hT : 0<T) (x : Slab M T) := StokesEvaluation.trace (scale M) hT x
abbrev mid {T : ℝ} (x : Slab M T) (t : ℝ) := SpectralInterpolation.middle M (x.1.2.1 t)

variable (B : H M →L[ℝ] H M →L[ℝ] H M)
variable {T ν : ℝ}

/-- The CLM B includes the sign of the physical convection. -/
def solves (hT : 0<T) (hν : 0<ν) (x : Slab M T) :=
  ∀ᵐ r ∂volume.restrict (Icc 0 T), (graphEquiv M b hT hν x).2 r = B (mid M x r) (mid M x r)

/-- An existing path is represented on every strictly shorter horizon
by the native nonlinear graph, with matching initial, continuous trace
and half-order readout. No closed-endpoint trace is imposed. -/
def prefixes (hν : 0<ν) (T : ℝ) (a : H M) (u q : ℝ → H M) :=
  ∀ S, ∀ hS : 0<S, S<T → ∃ x : Slab M S, x.1.1=a ∧ solves M b B hS hν x ∧
    EqOn (trace M hS x) u (Icc 0 S) ∧ mid M x =ᵐ[volume.restrict (Icc 0 S)] q

/-- Single time slices have zero Lebesgue measure. The signed projected
force on the half-open path therefore defines a native L² force on the
closed slab; the operator-norm bound is uniform up to its endpoint. -/
def force (q : ℝ → H M) (hq : MemLp q 4 (volume.restrict (Ioo 0 T))) : F M T :=
  let hc : MemLp q 4 (volume.restrict (Icc 0 T)) := by
    rwa [← Measure.restrict_congr_set (μ:=volume) (Ioo_ae_eq_Icc (a:=0) (b:=T))]
  B.holder 2 (hc.toLp q) (hc.toLp q)

theorem force_ae (q : ℝ → H M) (hq : MemLp q 4 (volume.restrict (Ioo 0 T))) :
    (force M B q hq : ℝ → H M) =ᵐ[volume.restrict (Icc 0 T)] fun r => B (q r) (q r) := by
  let hc : MemLp q 4 (volume.restrict (Icc 0 T)) := by
    rwa [← Measure.restrict_congr_set (μ:=volume) (Ioo_ae_eq_Icc (a:=0) (b:=T))]
  filter_upwards [B.coeFn_holder (r:=2) (hc.toLp q) (hc.toLp q),hc.coeFn_toLp] with r hf hr
  change B.holder 2 (hc.toLp q) (hc.toLp q) r = _
  rw [hf,hr]

theorem force_bound (q : ℝ → H M) (hq : MemLp q 4 (volume.restrict (Ioo 0 T))) :
    ‖force M B q hq‖ ≤ RetardedResponse.spatialNorm B*(eLpNorm q 4 (volume.restrict (Ioo 0 T))).toReal^2 := by
  let hc : MemLp q 4 (volume.restrict (Icc 0 T)) := by
    rwa [← Measure.restrict_congr_set (μ:=volume) (Ioo_ae_eq_Icc (a:=0) (b:=T))]
  have e := B.norm_holder_apply_apply_le (r:=2) (hc.toLp q) (hc.toLp q)
  have en : eLpNorm q 4 (volume.restrict (Icc 0 T)) = eLpNorm q 4 (volume.restrict (Ioo 0 T)) :=
    by rw [Measure.restrict_congr_set (μ:=volume) (Ioo_ae_eq_Icc (a:=0) (b:=T))]
  simpa only [Lp.norm_toLp,en,force,RetardedResponse.spatialNorm,sq,mul_assoc] using e

def closed (hT : 0<T) (hν : 0<ν) (a : H M) (q : ℝ → H M)
    (hq : MemLp q 4 (volume.restrict (Ioo 0 T))) : Slab M T :=
  (graphEquiv M b hT hν).symm (a,force M B q hq)

variable (hT : 0<T) (hν : 0<ν) (a : H M) (u q : ℝ → H M)
    (hq : MemLp q 4 (volume.restrict (Ioo 0 T))) (localPath : prefixes M b B hν T a u q)

theorem coordinates : graphEquiv M b hT hν (closed M b B hT hν a q hq) = (a,force M B q hq) :=
  (graphEquiv M b hT hν).apply_symm_apply _

/-- In unweighted Stokes coordinates the high-order state and its weak
time derivative satisfy an autonomous pointwise equation. -/
def fieldEquation (ν : ℝ) (high derivative : H M) :=
  derivative+ν • D M b high = B (SpectralInterpolation.middle M high) (SpectralInterpolation.middle M high)

theorem solves_iff {L : ℝ} (hL : 0<L) (hν : 0<ν) (x : Slab M L) :
    solves M b B hL hν x ↔ ∀ᵐ r ∂volume.restrict (Icc 0 L), fieldEquation M b B ν (x.1.2.1 r) (x.1.2.2 r) := by
  have E : ∀ᵐ r ∂volume.restrict (Icc 0 L), (graphEquiv M b hL hν x).2 r = x.1.2.2 r+ν • D M b (x.1.2.1 r) :=
    StokesGraph.coordinates_force_ae (J M) (D M b) ν x
  constructor
  · intro hx; filter_upwards [E,hx] with r he h
    exact he.symm.trans h
  · intro hx; filter_upwards [E,hx] with r he h
    exact he.trans h

theorem join_solves {S : ℝ} (hS : 0<S) (x : Slab M T) (y : Slab M S)
    (xs : solves M b B hT hν x) (ys : solves M b B hS hν y) (hm : y.1.1=trace M hT x T) :
    solves M b B (add_pos hT hS) hν (StokesJoin.atTrace (scale M) hT hS x y hm) := by
  apply (solves_iff M b B (add_pos hT hS) hν _).mpr
  exact StokesJoin.field_property (P:=fieldEquation M b B ν) x.1.2.1 x.1.2.2 y.1.2.1 y.1.2.2
    ((solves_iff M b B hT hν x).mp xs) ((solves_iff M b B hS hν y).mp ys)

private theorem agrees {S : ℝ} (hS : 0<S) (hST : S<T) (y : Slab M S) (hy : y.1.1=a)
    (ys : solves M b B hS hν y) (ym : mid M y =ᵐ[volume.restrict (Icc 0 S)] q) :
    let x := closed M b B hT hν a q hq
    EqOn (trace M hT x) (trace M hS y) (Icc 0 S) ∧
      (x.1.2.1 : ℝ → H M) =ᵐ[volume.restrict (Icc 0 S)] y.1.2.1 := by
  let x := closed M b B hT hν a q hq
  have coord := coordinates M b B hT hν a q hq
  have hi : x.1.1=y.1.1 := ((congrArg (Prod.fst (β:=F M T)) (graphEquiv_apply M b hT hν x)).symm.trans (congrArg Prod.fst coord)).trans hy.symm
  have leμ := ae_mono (volume.restrict_mono_set (show Icc 0 S ⊆ Icc 0 T from Icc_subset_Icc_right hST.le))
  have hf : ((graphEquiv M b hT hν x).2 : ℝ → H M) =ᵐ[volume.restrict (Icc 0 S)] (graphEquiv M b hS hν y).2 := by
    have efe : (graphEquiv M b hT hν x).2 = force M B q hq := congrArg Prod.snd coord
    apply Filter.EventuallyEq.trans (.of_forall (fun t => congrArg (fun z : F M T => z t) efe))
    filter_upwards [(force_ae M B q hq).filter_mono leμ,ys,ym] with t hx hy' hm
    exact (hx.trans (congrArg (fun z : H M => B z z) hm.symm)).trans hy'.symm
  have eq : EqOn (trace M hT x) (trace M hS y) (Icc 0 S) := fun _ hr =>
    StokesCausality.equal_history M b hT hS hν x y hi hf hr hST.le le_rfl
  refine ⟨eq,?_⟩
  filter_upwards [(StokesEvaluation.trace_ae (scale M) hT x).filter_mono leμ,StokesEvaluation.trace_ae (scale M) hS y,ae_restrict_mem measurableSet_Icc] with t hx hy' ht
  exact StokesCausality.injective_embedding M (hx.symm.trans ((eq ht).trans hy'))

include localPath

theorem trace_agrees : EqOn (trace M hT (closed M b B hT hν a q hq)) u (Ico 0 T) := by
  intro t ht
  obtain ⟨S,hS,hST⟩ := exists_between ht.2
  obtain ⟨x,hi,hs,hu,hm⟩ := localPath S (ht.1.trans_lt hS) hST
  have mem : t ∈ Icc 0 S := ⟨ht.1,hS.le⟩
  exact ((agrees M b B hT hν a q hq (ht.1.trans_lt hS) hST x hi hs hm).1 mem).trans (hu mem)

theorem middle_agrees :
    mid M (closed M b B hT hν a q hq) =ᵐ[volume.restrict (Icc 0 T)] q := by
  let x := closed M b B hT hν a q hq
  let R := {r : ℚ // 0<(r:ℝ) ∧ (r:ℝ)<T}
  have cover : Ioo (0:ℝ) T=⋃ r : R,Ioo (0:ℝ) ((r.1:ℚ):ℝ) := by
    ext t
    constructor
    · intro ht; obtain ⟨r,hr,hT'⟩ := exists_rat_btwn ht.2
      exact mem_iUnion.mpr ⟨⟨r,ht.1.trans hr,hT'⟩,ht.1,hr⟩
    · intro ht; obtain ⟨r,hr⟩ := mem_iUnion.mp ht; exact ⟨hr.1,hr.2.trans r.2.2⟩
  rw [← Measure.restrict_congr_set (μ:=volume) (Ioo_ae_eq_Icc (a:=0) (b:=T)),cover]
  apply (ae_restrict_iUnion_iff _ _).mpr
  intro r
  let S : ℝ := r.1
  obtain ⟨y,hi,ys,yu,ym⟩ := localPath S r.2.1 r.2.2
  have he := (agrees M b B hT hν a q hq r.2.1 r.2.2 y hi ys ym).2
  have hh : mid M x =ᵐ[volume.restrict (Icc 0 S)] q :=
    ((he.fun_comp (SpectralInterpolation.middle M))).trans ym
  exact hh.filter_mono (ae_mono (volume.restrict_mono_set Ioo_subset_Icc_self))

/-- The extension is itself a nonlinear solution on the whole closed
slab and has the unique strong left H^s limit of the original path. -/
theorem continuation :
    let x := closed M b B hT hν a q hq
    x.1.1 = a ∧ solves M b B hT hν x ∧ EqOn (trace M hT x) u (Ico 0 T) ∧
    Tendsto u (𝓝[<] T) (𝓝 (trace M hT x T)) := by
  let x := closed M b B hT hν a q hq
  have co := coordinates M b B hT hν a q hq
  have ea := trace_agrees M b B hT hν a u q hq localPath
  refine ⟨(congrArg Prod.fst (graphEquiv_apply M b hT hν x)).symm.trans (congrArg Prod.fst co),?_,ea,?_⟩
  · unfold solves
    have efe : (graphEquiv M b hT hν x).2=force M B q hq := congrArg Prod.snd co
    apply Filter.EventuallyEq.trans (.of_forall (fun t => congrArg (fun z : F M T => z t) efe))
    filter_upwards [force_ae M B q hq,middle_agrees M b B hT hν a u q hq localPath] with r hf hm
    rw [hf,hm]
  · have hc := (StokesEvaluation.trace_cont (scale M) hT x T (right_mem_Icc.mpr hT.le)).mono_left
      (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT hT))
    exact hc.congr' (Filter.mem_of_superset (Ico_mem_nhdsLT hT) (fun _ ht => ea ht))

omit localPath

def HasContinuation := ∀ T ν, ∀ (hT : 0<T) (hν : 0<ν) (a : H M) (u q : ℝ → H M),
  MemLp q 4 (volume.restrict (Ioo 0 T)) → prefixes M b B hν T a u q →
    ∃ x : Slab M T, x.1.1=a ∧ solves M b B hT hν x ∧ EqOn (trace M hT x) u (Ico 0 T) ∧
      Tendsto u (𝓝[<] T) (𝓝 (trace M hT x T))

theorem hasContinuation : HasContinuation M b B := fun _ _ hT hν a u q hq p =>
  ⟨closed M b B hT hν a q hq,continuation M b B hT hν a u q hq p⟩

def signed {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (A : H →L[ℝ] H →L[ℝ] H) := -A

theorem euclidean (n : ℕ) : HasContinuation (FourierTrace.euclidean (n+2)) true (signed (SpatialFlux.Euclidean.B n)) :=
  hasContinuation _ _ _

theorem periodic (n : ℕ) : HasContinuation (FourierTrace.periodic (n+2) false) true (signed (SpatialFlux.Periodic.B n false)) :=
  hasContinuation _ _ _

#print axioms join_solves
#print axioms euclidean
#print axioms periodic
#print axioms force_bound
#print axioms continuation
end
end AttackOnStokes.Bridges.CriticalEndpoint
