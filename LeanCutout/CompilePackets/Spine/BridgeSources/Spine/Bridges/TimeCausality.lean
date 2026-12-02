
import Spine.Bridges.TimeCuts
import Spine.Bridges.StokesCausality

namespace AttackOnStokes.Bridges.TimeCausality

open MeasureTheory Set StokesSpectrum FourierTrace TimePartition TimeCuts
open scoped ENNReal Interval

noncomputable section

variable {V A : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]

private theorem prefix_mask {T t : ℝ} (ht : t ≤ T) (f : Force V T) :
    (mask T t f : ℝ → V) =ᵐ[volume.restrict (Icc 0 t)] f := by
  have he := (mask_ae t f).filter_mono (ae_mono (volume.restrict_mono_set (Icc_subset_Icc_right ht)))
  have hh : ∀ᵐ x ∂volume.restrict (Icc 0 t), x ∈ Ioc 0 t := by
    rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ:=volume) (a:=0) (b:=t))]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [he,hh] with r h hr; simpa [hr] using h

private theorem eq_mask {T t : ℝ} {f g : Force V T}
    (eq : (f : ℝ → V) =ᵐ[volume.restrict (Icc 0 t)] g) :
    mask T t f = mask T t g := by
  apply Lp.ext
  have ee := (ae_imp_of_ae_restrict eq).filter_mono (ae_mono (Measure.restrict_le_self (μ:=volume) (s:=Icc 0 T)))
  filter_upwards [mask_ae t f,mask_ae t g,ee] with r hf hg he
  rw [hf,hg]; by_cases hr : r ∈ Ioc 0 t
  · simp [hr,he (Ioc_subset_Icc_self hr)]
  · simp [hr]

private theorem keep_fst {T t : ℝ} (x : Data A V T) : (keepData T t x).fst = x.fst := rfl

private theorem keep_eq {T t : ℝ} {x y : Data A V T} (initial : x.fst = y.fst)
    (force : mask T t x.snd = mask T t y.snd) : keepData T t x = keepData T t y :=
  WithLp.ofLp_injective 2 (congrArg₂ Prod.mk initial force)

private theorem congr_force {T t : ℝ} {a b f g : Force V T} (ha : a=f) (hb : b=g)
    (e : (f : ℝ → V) =ᵐ[volume.restrict (Icc 0 t)] g) : (a : ℝ → V) =ᵐ[volume.restrict (Icc 0 t)] b := by subst a; subst b; exact e

private theorem first {A B : Type*} {p : A × B} {a : A} {b : B} (h : p=(a,b)) : p.1=a := congrArg Prod.fst h
private theorem second {A B : Type*} {p : A × B} {a : A} {b : B} (h : p=(a,b)) : p.2=b := congrArg Prod.snd h

variable {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α)

abbrev PhysicalData (T : ℝ) := Data (H M) (H M) T

/-- Solve the native Stokes problem from weighted Hilbert graph coordinates.
The forcing coordinate is normalized by 1/√ν in those coordinates. -/
def solve (b : Bool) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (x : PhysicalData M T) :=
  (graphEquiv M b hT hν).symm (x.fst, Real.sqrt ν • x.snd)

private theorem solver_prefix (b : Bool) {T t ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (ht : t ≤ T)
    (x : PhysicalData M T) :
    ((solve M b hT hν x).1.2.1 : ℝ → H M) =ᵐ[volume.restrict (Icc 0 t)]
      (solve M b hT hν (keepData T t x)).1.2.1 := by
  let y := keepData T t x
  let u := solve M b hT hν x
  let v := solve M b hT hν y
  let S := graphEquiv M b hT hν
  have su : S u = (x.fst,Real.sqrt ν • x.snd) := S.apply_symm_apply _
  have sv : S v = (y.fst,Real.sqrt ν • y.snd) := S.apply_symm_apply _
  have et (z : StokesGraph.trajectories (J M) T) : (S z).1 = z.1.1 := congrArg Prod.fst (graphEquiv_apply M b hT hν z)
  have tu : u.1.1 = x.fst := (et u).symm.trans (first su)
  have tv : v.1.1 = y.fst := (et v).symm.trans (first sv)
  have tr : u.1.1 = v.1.1 := tu.trans ((keep_fst x).symm.trans tv.symm)
  have eq : ((S u).2 : ℝ → H M) =ᵐ[volume.restrict (Icc 0 t)] (S v).2 := by
    have eu := second su
    have ev := second sv
    apply congr_force eu ev
    change ((Real.sqrt ν • x.snd : F M T) : ℝ → H M) =ᵐ[_] ((Real.sqrt ν • mask T t x.snd : F M T) : ℝ → H M)
    have leμ := ae_mono (volume.restrict_mono_set (show Icc 0 t ⊆ Icc 0 T from Icc_subset_Icc_right ht))
    filter_upwards [(Lp.coeFn_smul (Real.sqrt ν) x.snd).filter_mono leμ,
      (Lp.coeFn_smul (Real.sqrt ν) (mask T t x.snd)).filter_mono leμ,prefix_mask ht x.snd] with r h1 h2 h3
    exact h1.trans ((congrArg (fun z : H M => Real.sqrt ν • z) h3.symm).trans h2.symm)
  exact StokesCausality.prefix_uniqueness M b hT hν ht u v tr eq

/-- A response whose forcing is the pointwise convection of the actual
Stokes trajectory is causal on every physical time-cell prefix. -/
theorem prefix_response (b : Bool) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (K : PhysicalData M T →L[ℝ] PhysicalData M T) (L : ℝ → H M → H M)
    (zeroTrace : ∀ x, (K x).fst = 0)
    (forcing : ∀ x, ((K x).snd : ℝ → H M) =ᵐ[volume.restrict (Icc 0 T)]
      fun t => L t ((solve M b hT hν x).1.2.1 t))
    {m : ℕ} (q : Mesh T m) (i : ℕ) (x : PhysicalData M T) :
    prefixCut q i (K x) = prefixCut q i (K (prefixCut q i x)) := by
  cases i with
  | zero => simp [prefixCut]
  | succ i =>
    let t := atCut q i
    have mem := atCut_bounds q i
    change keepData T t (K x) = keepData T t (K (keepData T t x))
    apply keep_eq (x:=K x) (y:=K (keepData T t x)) ((zeroTrace x).trans (zeroTrace (keepData T t x)).symm)
    change mask T t (K x).snd = mask T t (K (keepData T t x)).snd
    apply eq_mask
    let l := ae_mono (volume.restrict_mono_set (show Icc 0 t ⊆ Icc 0 T from Icc_subset_Icc_right mem.2))
    filter_upwards [(forcing x).filter_mono l,(forcing (keepData T t x)).filter_mono l,
      solver_prefix M b hT hν mem.2 x] with r a c e
    exact a.trans ((congrArg (L r) e).trans c.symm)

#print axioms prefix_response
end
end AttackOnStokes.Bridges.TimeCausality
