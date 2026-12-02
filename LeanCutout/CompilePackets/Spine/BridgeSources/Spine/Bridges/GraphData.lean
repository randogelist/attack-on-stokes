import Spine.Bridges.GraphInterpolation
import Spine.Bridges.TimeCuts

namespace AttackOnStokes.Bridges.GraphData
open MeasureTheory Set FourierTrace StokesSpectrum
open scoped ENNReal Interval

noncomputable section

local instance : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩
variable {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α)

abbrev Data (T : ℝ) := TimeCuts.Data (H M) (H M) T
abbrev L4 (T : ℝ) := Lp (H M) 4 (volume.restrict (Icc 0 T))

/-- The actual Stokes inverse expressed in weighted Hilbert data coordinates. -/
def solve (b : Bool) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) : Data M T →L[ℝ] GraphInterpolation.slab M T :=
  let W := (WithLp.prodContinuousLinearEquiv 2 ℝ (H M) (F M T)).toContinuousLinearMap
  let L := (ContinuousLinearMap.fst ℝ (H M) (F M T)).prod (Real.sqrt ν • ContinuousLinearMap.snd ℝ (H M) (F M T))
  (graphEquiv M b hT hν).symm.toContinuousLinearMap.comp (L.comp W)

theorem data_eq (b : Bool) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (x : Data M T) :
    graphEquiv M b hT hν (solve M b hT hν x) = (x.fst,Real.sqrt ν • x.snd) :=
  (graphEquiv M b hT hν).apply_symm_apply _

private theorem pair_first {A B : Type*} {p : A × B} {a : A} {b : B} (h : p=(a,b)) : p.1=a := congrArg Prod.fst h
private theorem pair_second {A B : Type*} {p : A × B} {a : A} {b : B} (h : p=(a,b)) : p.2=b := congrArg Prod.snd h

private theorem scale_sq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ν : ℝ} (hν : 0 < ν) (f : V) :
    ‖Real.sqrt ν • f‖^2/ν = ‖f‖^2 := by
  rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hν.le]
  field_simp [hν.ne']

theorem weighted (b : Bool) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (x : Data M T) :
    GraphInterpolation.graphEnergy M b hT hν (solve M b hT hν x) = ‖x‖^2 := by
  let u := solve M b hT hν x
  have e := data_eq M b hT hν x
  have eu : (graphEquiv M b hT hν u).1 = u.1.1 := congrArg Prod.fst (graphEquiv_apply M b hT hν u)
  have et : u.1.1 = x.fst := eu.symm.trans (pair_first e)
  have ef : (graphEquiv M b hT hν u).2 = Real.sqrt ν • x.snd := pair_second e
  change ‖u.1.1‖^2 + ‖(graphEquiv M b hT hν u).2‖^2/ν = _
  have hs := congrArg₂ (fun (a : H M) (f : F M T) => ‖a‖^2+‖f‖^2/ν) et ef
  apply hs.trans
  exact (congrArg (fun r : ℝ => ‖x.fst‖^2+r) (scale_sq hν (x.snd : TimeCuts.Force (H M) T))).trans (WithLp.prod_norm_sq_eq_of_L2 x).symm

def Bounded (b : Bool) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (c : ℝ) : Prop :=
  ∀ x : GraphInterpolation.slab M T,
    IntegrableOn (fun t => GraphInterpolation.middleSize M x t^4) (Icc 0 T) ∧
      (∫ t in Icc 0 T, GraphInterpolation.middleSize M x t^4) ≤ c^4 * (GraphInterpolation.graphEnergy M b hT hν x)^2

variable {b : Bool} {T ν c : ℝ} {hT : 0 < T} {hν : 0 < ν}

/-- The true normalized half-order Fourier coefficients along a solved trajectory. -/
def mid (x : Data M T) (t : ℝ) := SpectralInterpolation.middle M ((solve M b hT hν x).1.2.1 t)

variable (Q : Bounded M b hT hν c)
include Q

private theorem mem4 (x : Data M T) : MemLp (mid M (b:=b) (hT:=hT) (hν:=hν) x) 4 (volume.restrict (Icc 0 T)) := by
  let u := solve M b hT hν x
  have hm := (SpectralInterpolation.middle M).continuous.comp_aestronglyMeasurable (Lp.memLp u.1.2.1).1
  apply (integrable_norm_rpow_iff hm (by norm_num : (4:ℝ≥0∞)≠0) (by norm_num)).mp
  simpa only [ENNReal.toReal_ofNat,Real.rpow_ofNat,GraphInterpolation.middleSize,IntegrableOn] using (Q u).1

def toL4 (x : Data M T) : L4 M T := (mem4 M Q x).toLp _

theorem toL4_ae (x : Data M T) : (toL4 M Q x : ℝ → H M) =ᵐ[volume.restrict (Icc 0 T)] mid M (b:=b) (hT:=hT) (hν:=hν) x :=
  (mem4 M Q x).coeFn_toLp

theorem norm_fourth (x : Data M T) :
    ‖toL4 M Q x‖^4 = ∫ t in Icc 0 T, ‖mid M (b:=b) (hT:=hT) (hν:=hν) x t‖^4 := by
  let f := mid M (b:=b) (hT:=hT) (hν:=hν) x
  have h := mem4 M Q x
  change ‖h.toLp f‖^4 = _
  have formula : ‖h.toLp f‖ = (∫ t in Icc 0 T, ‖f t‖^4)^((4:ℝ)⁻¹) := by
    rw [Lp.norm_toLp,eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),← ENNReal.toReal_rpow,← integral_toReal]
    · simp [one_div]
    · simp_rw [← ofReal_norm]
      exact (ENNReal.measurable_ofReal.comp_aemeasurable h.1.norm.aemeasurable).pow_const _
    · exact .of_forall fun x => ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simp)
  rw [formula]
  have hi : 0 ≤ ∫ t in Icc 0 T, ‖f t‖^4 := integral_nonneg_of_ae (.of_forall fun _ => by positivity)
  change ((∫ t in Icc 0 T, ‖f t‖^4)^((4:ℝ)⁻¹))^4 = _
  rw [← Real.rpow_natCast _ 4,← Real.rpow_mul hi]
  norm_num
  rfl

theorem norm_toL4 (hc : 0 ≤ c) (x : Data M T) : ‖toL4 M Q x‖ ≤ c*‖x‖ := by
  have H := (Q (solve M b hT hν x)).2
  have E := congrArg (fun z : ℝ => c^4*z^2) (weighted M b hT hν x)
  have scalar (r : ℝ) : c^4*(r^2)^2 = (c*r)^4 := by ring
  have P := (norm_fourth M Q x).le.trans (H.trans_eq (E.trans (scalar ‖x‖)))
  exact le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (mul_nonneg hc (norm_nonneg x)) P

omit Q
private def promote {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (read : X →L[ℝ] Lp E 2 μ) (lift : X → Lp E 4 μ)
    (ae : ∀ x, (lift x : Ω → E) =ᵐ[μ] read x) (c : ℝ) (bound : ∀ x, ‖lift x‖ ≤ c*‖x‖) : X →L[ℝ] Lp E 4 μ :=
  let L : X →ₗ[ℝ] Lp E 4 μ := {
    toFun := lift
    map_add' x y := by
      apply Lp.ext
      have e := ae (x+y); rw [map_add] at e
      filter_upwards [e,Lp.coeFn_add (read x) (read y),ae x,ae y,Lp.coeFn_add (lift x) (lift y)] with t h r f g v
      exact h.trans (r.trans ((congrArg₂ (·+·) f.symm g.symm).trans v.symm))
    map_smul' a x := by
      apply Lp.ext
      have e := ae (a • x); rw [map_smul] at e
      filter_upwards [e,Lp.coeFn_smul a (read x),ae x,Lp.coeFn_smul a (lift x)] with t h r f v
      exact h.trans (r.trans ((congrArg (fun z : E => a • z) f.symm).trans v.symm)) }
  L.mkContinuous c bound

private def lowerRead (b : Bool) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) : Data M T →L[ℝ] F M T :=
  let hi := (ContinuousLinearMap.fst ℝ (F M T) (F M T)).comp (ContinuousLinearMap.snd ℝ (H M) (F M T × F M T))
  let read := hi.comp (StokesGraph.trajectories (J M) T).subtypeL
  ((SpectralInterpolation.middle M).compLpL 2 (volume.restrict (Icc 0 T))).comp (read.comp (solve M b hT hν))

private theorem lowerRead_ae (x : Data M T) :
    (lowerRead M b hT hν x : ℝ → H M) =ᵐ[volume.restrict (Icc 0 T)] mid M (b:=b) (hT:=hT) (hν:=hν) x :=
  (SpectralInterpolation.middle M).coeFn_compLp ((solve M b hT hν x).1.2.1)

include Q

private theorem reads_agree (x : Data M T) : (toL4 M Q x : ℝ → H M) =ᵐ[volume.restrict (Icc 0 T)] lowerRead M b hT hν x := by
  filter_upwards [toL4_ae M Q x,lowerRead_ae M (b:=b) (hT:=hT) (hν:=hν) x] with r h1 h2
  exact h1.trans h2.symm

/-- The genuine continuous graph-to-L⁴ map, with the half-order Fourier
field as representative on the physical time slab. -/
def embedding (hc : 0 ≤ c) : Data M T →L[ℝ] L4 M T :=
  promote (X:=Data M T) (E:=H M) (μ:=volume.restrict (Icc 0 T)) (lowerRead M b hT hν) (toL4 M Q)
    (reads_agree M Q) c (norm_toL4 M Q hc)

theorem embedding_ae (hc : 0 ≤ c) (x : Data M T) :
    (embedding M Q hc x : ℝ → H M) =ᵐ[volume.restrict (Icc 0 T)] mid M (b:=b) (hT:=hT) (hν:=hν) x := toL4_ae M Q x

theorem embedding_bound (hc : 0 ≤ c) (x : Data M T) : ‖embedding M Q hc x‖ ≤ c*‖x‖ := norm_toL4 M Q hc x

#print axioms embedding
#print axioms weighted
#print axioms norm_toL4
end
end AttackOnStokes.Bridges.GraphData
