import Spine.Bridges.O3PeriodicTransportSkew
import Spine.Bridges.O3PeriodicCrossTest
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# O3.4: periodic physical signed rate

The only reference inputs are the positive-time classical momentum
equation, its actual L² velocity readout and identification of its
classical first derivatives with its physical energy gradient.
Pressure elimination and viscous integration by parts use the native
weak tests. The H¹ transport skew identity retains the original
error gradient.

No weak trajectory is assumed smooth. This is a proof candidate;
neither the imports nor this file have a new native work-pass receipt.
-/
namespace AttackOnStokes.Bridges.O3PeriodicSignedRate
open MeasureTheory Set Filter Function
open scoped ENNReal InnerProductSpace ContDiff Topology BigOperators
open D3_QFB.EnergyPath O3TestGeometry O3CrossEnergy
open O3MomentumLocalization O3CrossBoundaryLimit O3PeriodicCrossTest
open O2PeriodicKineticCalibration O2PeriodicGradientReadout

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

private abbrev M (d : ℕ) := periodic d
local instance (d : ℕ) : IsFiniteMeasure (M d).μ := by
  change IsFiniteMeasure (Measure.pi (fun _ : Fin d =>
    (AddCircle.haarAddCircle : Measure (AddCircle (1:ℝ)))))
  infer_instance

section SpatialTests
variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem chart_smooth {f : Torus d → F} (hf : test (M d) f) :
    ContDiff ℝ ∞ (fun x : Vec d => f ((periodicCover d).q x)) := by
  let C := periodicCover d
  simpa only [C.translate_eq,zero_add] using hf.2 (C.q 0)

private theorem test_continuous {f : Torus d → F} (hf : test (M d) f) :
    Continuous f :=
  (periodicCover d).openQuotient.isQuotientMap.continuous_iff.mpr
    (chart_smooth hf).continuous

private theorem test_mem {f : Torus d → F} (hf : test (M d) f) (p : ℝ≥0∞) :
    MemLp f p (M d).μ :=
  (test_continuous hf).memLp_of_hasCompactSupport hf.1

/-- Smooth derivatives are again genuine compact spatial tests. -/
theorem derivative_test {f : Torus d → F} (hf : test (M d) f) (i : Fin d) :
    test (M d) (dx (M d) f i) := by
  let C := periodicCover d
  let e : Vec d := EuclideanSpace.single i 1
  let g := fun x : Vec d => f (C.q x)
  have hc : ContDiff ℝ ∞ g := chart_smooth hf
  have read (x : Vec d) : dx (M d) f i (C.q x) = fderiv ℝ g x e := by
    have H : HasDerivAt (fun r : ℝ => x+r • e) e 0 := by
      simpa only [zero_add] using (hasDerivAt_const (0:ℝ) x).add
        ((hasDerivAt_id (0:ℝ)).smul_const e)
    have h := (hc.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq H (by simp)
    simpa only [dx,C.translate_eq,Function.comp_def,g,e] using h.deriv
  refine ⟨HasCompactSupport.of_compactSpace _,?_⟩
  intro x
  obtain ⟨y,rfl⟩ := C.openQuotient.surjective x
  have hd : ContDiff ℝ ∞ (fun z : Vec d => fderiv ℝ g z e) :=
    (hc.fderiv_right (by simp)).clm_apply contDiff_const
  convert hd.comp (contDiff_const.add contDiff_id) using 1
  funext z
  rw [C.translate_eq,read]

/-- Every positive-time smooth spatial slice is a native compact test. -/
theorem slice_test (b : ℝ → Torus d → F)
    (smooth : ∀ x : Torus d, ContDiffOn ℝ ∞
      (fun z : ℝ × Vec d => b z.1 ((M d).translate x z.2)) (Ioi 0 ×ˢ univ))
    {t : ℝ} (ht : 0 < t) : test (M d) (b t) := by
  refine ⟨HasCompactSupport.of_compactSpace _,?_⟩
  intro x
  rw [← contDiffOn_univ]
  exact (smooth x).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun z _ => ⟨ht,mem_univ z⟩)
end SpatialTests

section Spatial
variable {d : ℕ}
private abbrev Raw {d : ℕ} := Torus d → Vec d
private abbrev Grad {d : ℕ} := Fin d → Torus d → Vec d

private theorem inner_integrable {u v : Raw (d:=d)}
    (hu : MemLp u 2 (M d).μ) (hv : MemLp v 2 (M d).μ) :
    Integrable (fun x => ⟪u x,v x⟫_ℝ) (M d).μ :=
  (hu.norm.integrable_mul hv.norm).mono'
    (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (.of_forall fun x => norm_inner_le_norm _ _)

private theorem coord_mem {u : Raw (d:=d)} (hu : MemLp u 2 (M d).μ) (i : Fin d) :
    MemLp (fun x => u x i) 2 (M d).μ :=
  hu.continuousLinearMap_comp (PiLp.proj 2 (fun _ : Fin d => ℝ) i)

def transportDensity (a u : Raw (d:=d)) (g : Grad (d:=d)) (x : Torus d) : ℝ :=
  ∑ i, a x i*⟪u x,g i x⟫_ℝ

/-- The two energy factors and a bounded test derivative suffice for
the transport work; no totalized spatial integral is used. -/
theorem transport_integrable (a u : Raw (d:=d)) (g : Grad (d:=d))
    (ha : MemLp a 2 (M d).μ) (hu : MemLp u 2 (M d).μ)
    (hg : ∀ i, MemLp (g i) ∞ (M d).μ) :
    Integrable (transportDensity a u g) (M d).μ := by
  unfold transportDensity
  apply integrable_finsetSum
  intro i _
  have hL : MemLp (fun x => ‖u x‖*‖g i x‖) 2 (M d).μ :=
    (hg i).norm.mul' hu.norm
  apply (ha.norm.integrable_mul hL).mono'
    ((coord_mem ha i).aestronglyMeasurable.mul
      (hu.aestronglyMeasurable.inner (hg i).aestronglyMeasurable))
  filter_upwards with x
  rw [norm_mul,Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (PiLp.norm_apply_le (a x) i) (norm_inner_le_norm _ _)
    (norm_nonneg _) (norm_nonneg _)

private theorem div_term_integrable {u : Raw (d:=d)}
    (hu : MemLp u 2 (M d).μ) {p : Torus d → ℝ} (hp : test (M d) p) :
    Integrable (fun x => ∑ i : Fin d,u x i*dx (M d) p i x) (M d).μ :=
  integrable_finsetSum Finset.univ (fun i _ =>
    (coord_mem hu i).integrable_mul (test_mem (derivative_test hp i) 2))

theorem weakDiv_sub (u v : Raw (d:=d))
    (hu : MemLp u 2 (M d).μ) (hv : MemLp v 2 (M d).μ)
    (du : weakDiv (M d) u) (dv : weakDiv (M d) v) :
    weakDiv (M d) (fun x => u x-v x) := by
  intro p hp
  have h := integral_sub (div_term_integrable hu hp) (div_term_integrable hv hp)
  calc
    _ = ∫ x, (∑ i : Fin d,u x i*dx (M d) p i x)-
        (∑ i : Fin d,v x i*dx (M d) p i x) ∂(M d).μ := by
      apply integral_congr_ae
      exact .of_forall fun x => by
        simp only [PiLp.sub_apply,sub_mul,Finset.sum_sub_distrib]
    _ = 0 := by rw [h,du p hp,dv p hp,sub_zero]

theorem weakDiv_congr {u v : Raw (d:=d)} (he : u=ᵐ[(M d).μ] v)
    (h : weakDiv (M d) u) : weakDiv (M d) v := by
  intro p hp
  rw [← h p hp]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

private theorem self_test {b : Raw (d:=d)} (hb : test (M d) b) :
    test (M d) (fun x => ⟪b x,b x⟫_ℝ) :=
  ⟨HasCompactSupport.of_compactSpace _,fun x => (hb.2 x).inner ℝ (hb.2 x)⟩

private theorem self_dx {b : Raw (d:=d)} (hb : test (M d) b)
    (i : Fin d) (x : Torus d) :
    dx (M d) (fun x => ⟪b x,b x⟫_ℝ) i x =
      2*⟪b x,dx (M d) b i x⟫_ℝ := by
  let f := fun r : ℝ => b ((M d).translate x (r • EuclideanSpace.single i 1))
  have hd : DifferentiableAt ℝ f 0 :=
    ((hb.2 x).comp (contDiff_id.smul contDiff_const)).differentiable (by simp) _
  change deriv (fun r : ℝ => ⟪f r,f r⟫_ℝ) 0 = _
  rw [deriv_inner_apply ℝ hd hd,show f 0=b x from by
    simp [f,O3TestGeometry.origin (M d) (periodicCover d)]]
  change ⟪b x,dx (M d) b i x⟫_ℝ+⟪dx (M d) b i x,b x⟫_ℝ=_
  rw [real_inner_comm (dx (M d) b i x)]
  ring

/-- The classical self-transport term cancels against the actual
weak divergence; neither advector nor error needs pointwise derivatives. -/
theorem self_transport_zero (w b : Raw (d:=d))
    (hb : test (M d) b) (div : weakDiv (M d) w) :
    (∫ x,transportDensity w b (fun i => dx (M d) b i) x ∂(M d).μ)=0 := by
  have H := div _ (self_test hb)
  have he : (∫ x, ∑ i : Fin d,w x i*
      dx (M d) (fun y => ⟪b y,b y⟫_ℝ) i x ∂(M d).μ) =
      2*(∫ x,transportDensity w b (fun i => dx (M d) b i) x ∂(M d).μ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun x => by
      unfold transportDensity
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [self_dx hb i x]
      ring
  linarith only [H,he]

/-- Viscosity is paired against the original weak gradient, not a
pointwise derivative of the weak velocity. -/
theorem laplace_pairing (u b : Raw (d:=d)) (g : Grad (d:=d))
    (hu : MemLp u 2 (M d).μ) (hg : ∀ i, MemLp (g i) 2 (M d).μ)
    (hb : test (M d) b) (weak : weakGradient (M d) u g) :
    (∫ x,∑ i : Fin d,⟪u x,dx (M d) (dx (M d) b i) i x⟫_ℝ ∂(M d).μ) =
      -(∫ x,∑ i : Fin d,⟪g i x,dx (M d) b i x⟫_ℝ ∂(M d).μ) := by
  rw [integral_finsetSum Finset.univ (fun i _ => inner_integrable hu
      (test_mem (derivative_test (derivative_test hb i) i) 2)),
    integral_finsetSum Finset.univ (fun i _ => inner_integrable (hg i)
      (test_mem (derivative_test hb i) 2)),← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  linarith only [weak i (dx (M d) b i) (derivative_test hb i)]

/-- Integrated signed-rate calculation on a single genuine slice.
The skew input is the physical H¹ transport identity proved by
O3PeriodicTransportSkew, not an equality of solutions. -/
theorem signed_slice (nu : ℝ) (u b bt : Raw (d:=d))
    (g : Grad (d:=d)) (p : Torus d → ℝ)
    (hu : MemLp u 2 (M d).μ) (hg : ∀ i, MemLp (g i) 2 (M d).μ)
    (hb : test (M d) b) (hp : test (M d) p)
    (divu : weakDiv (M d) u) (divw : weakDiv (M d) (fun x => u x-b x))
    (weak : weakGradient (M d) u g)
    (momentum : ∀ x, bt x+(∑ i : Fin d,b x i • dx (M d) b i x)+
      (∑ i : Fin d,dx (M d) p i x • EuclideanSpace.single i 1) =
      nu • (∑ i : Fin d,dx (M d) (dx (M d) b i) i x))
    (skew : Integrable (fun x => ∑ i : Fin d,(u x-b x) i*
      (⟪g i x-dx (M d) b i x,b x⟫_ℝ+
        ⟪u x-b x,dx (M d) b i x⟫_ℝ)) (M d).μ ∧
      (∫ x,∑ i : Fin d,(u x-b x) i*
      (⟪g i x-dx (M d) b i x,b x⟫_ℝ+
        ⟪u x-b x,dx (M d) b i x⟫_ℝ) ∂(M d).μ)=0) :
    (∫ x,⟪u x,bt x⟫_ℝ+transportDensity u u (fun i => dx (M d) b i) x-
      nu*(∑ i : Fin d,⟪g i x,dx (M d) b i x⟫_ℝ) ∂(M d).μ) =
    -(∫ x,∑ i : Fin d,(u x-b x) i*⟪g i x-dx (M d) b i x,b x⟫_ℝ
      ∂(M d).μ)-
      2*nu*(∫ x,∑ i : Fin d,⟪g i x,dx (M d) b i x⟫_ℝ ∂(M d).μ) := by
  let w := fun x => u x-b x
  let D := fun i => dx (M d) b i
  let A := transportDensity w w D
  let B := transportDensity w b D
  let P := fun x => ∑ i : Fin d,u x i*dx (M d) p i x
  let L := fun x => ∑ i : Fin d,⟪u x,dx (M d) (D i) i x⟫_ℝ
  let J := fun x => ∑ i : Fin d,⟪g i x,D i x⟫_ℝ
  let R := fun x => ∑ i : Fin d,w x i*⟪g i x-D i x,b x⟫_ℝ
  have hB := test_mem hb 2
  have hW : MemLp w 2 (M d).μ := hu.sub hB
  have hD (i : Fin d) := derivative_test hb i
  have iA : Integrable A (M d).μ :=
    transport_integrable w w D hW hW (fun i => test_mem (hD i) ∞)
  have iB : Integrable B (M d).μ :=
    transport_integrable w b D hW hB (fun i => test_mem (hD i) ∞)
  have iP : Integrable P (M d).μ := div_term_integrable hu hp
  have iL : Integrable L (M d).μ := integrable_finsetSum Finset.univ
    (fun i _ => inner_integrable hu (test_mem (derivative_test (hD i) i) 2))
  have iJ : Integrable J (M d).μ := integrable_finsetSum Finset.univ
    (fun i _ => inner_integrable (hg i) (test_mem (hD i) 2))
  have eSkew (x : Torus d) :
      (∑ i : Fin d,(u x-b x) i*
        (⟪g i x-D i x,b x⟫_ℝ+⟪u x-b x,D i x⟫_ℝ)) = R x+A x := by
    simp only [R,A,transportDensity,w,mul_add,Finset.sum_add_distrib]
  have iRA : Integrable (fun x => R x+A x) (M d).μ :=
    skew.1.congr (.of_forall eSkew)
  have iR : Integrable R (M d).μ :=
    (iRA.sub iA).congr (.of_forall fun x => by simp)
  have eRA : (∫ x,R x ∂(M d).μ)+(∫ x,A x ∂(M d).μ)=0 := by
    rw [← integral_add iR iA,← integral_congr_ae (.of_forall eSkew)]
    exact skew.2
  have eB : (∫ x,B x ∂(M d).μ)=0 := self_transport_zero w b hb divw
  have eP : (∫ x,P x ∂(M d).μ)=0 := divu p hp
  have eL : (∫ x,L x ∂(M d).μ)=-(∫ x,J x ∂(M d).μ) :=
    laplace_pairing u b g hu hg hb weak
  have e (x : Torus d) :
      ⟪u x,bt x⟫_ℝ+transportDensity u u D x-nu*J x =
        A x+B x-P x+nu*L x-nu*J x := by
    have H := congrArg (fun z : Vec d => ⟪u x,z⟫_ℝ) (momentum x)
    simp only [inner_add_right,inner_sum,real_inner_smul_right,
      EuclideanSpace.inner_single_right, RCLike.conj_to_real,
      mul_one] at H
    have eC : (∑ i : Fin d,b x i*⟪u x,D i x⟫_ℝ)+A x+B x =
        transportDensity u u D x := by
      unfold A B transportDensity w
      simp only [PiLp.sub_apply,inner_sub_left,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hP : (∑ i : Fin d,dx (M d) p i x*u x i)=P x := by
      unfold P
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    change ⟪u x,bt x⟫_ℝ+(∑ i : Fin d,b x i*⟪u x,D i x⟫_ℝ)+
      (∑ i : Fin d,dx (M d) p i x*u x i)=nu*L x at H
    rw [hP] at H
    linarith only [H,eC]
  change (∫ x,⟪u x,bt x⟫_ℝ+transportDensity u u D x-nu*J x ∂(M d).μ) =
    -(∫ x,R x ∂(M d).μ)-2*nu*(∫ x,J x ∂(M d).μ)
  rw [integral_congr_ae (.of_forall e),
    integral_sub (((iA.add iB).sub iP).add (iL.const_mul nu)) (iJ.const_mul nu),
    integral_add ((iA.add iB).sub iP) (iL.const_mul nu),
    integral_sub (iA.add iB) iP,integral_add iA iB,
    integral_const_mul,integral_const_mul]
  linarith only [eRA,eB,eP,eL]
end Spatial

section Path
variable {d : ℕ} {nu : ℝ} {a : Field (M d)}
variable {U V : ℝ → Field (M d)}
variable (h : Witness (M d) nu a U) (v : Witness (M d) nu a V)

/-- The positive-time reference uses the actual classical pressure,
velocity and the gradient already present in the physical witness.
The time-zero gradient need not have a classical representative. -/
structure ClassicalReadout (b : Velocity (d:=d) (Ω:=Torus d))
    (p : ℝ → Torus d → ℝ) : Prop where
  smooth : PositiveSmooth (M d) b
  pressureSmooth : ∀ x : Torus d, ContDiffOn ℝ ∞
    (fun z : ℝ × Vec d => p z.1 ((M d).translate x z.2)) (Ioi 0 ×ˢ univ)
  solenoidal : PositiveDivFree (M d) b
  velocity : ∀ t, 0 < t → (fun x => V t x) =ᵐ[(M d).μ] b t
  gradient : ∀ᵐ t ∂volume.restrict (Ioi 0),
    ∀ i, v.grad t i =ᵐ[(M d).μ] dx (M d) (b t) i
  momentum : ∀ t, 0 < t → ∀ x,
    deriv (fun s => b s x) t+(∑ i : Fin d,b t x i • dx (M d) (b t) i x)+
      (∑ i : Fin d,dx (M d) (p t) i x • EuclideanSpace.single i 1) =
      nu • (∑ i : Fin d,dx (M d) (dx (M d) (b t) i) i x)

theorem positive_cancellation (b : Velocity (d:=d) (Ω:=Torus d))
    (p : ℝ → Torus d → ℝ) (ref : ClassicalReadout v b p) :
    PositiveCancellation (M d) h v b := by
  have sub : volume.restrict (Ioi (0:ℝ)) ≤ volume.restrict (Ici 0) :=
    Measure.restrict_mono Ioi_subset_Ici_self le_rfl
  filter_upwards [ae_mono sub h.gradient,
    ae_mono sub (O3ErrorGradient.original_error_gradient (M d) (periodicCover d) h v),
    ref.gradient,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))]
    with t hg he hgrad ht
  let w := U t-V t
  let g : Fin d → Field (M d) :=
    fun i => (he.2.1 i).toLp (fun x => h.grad t i x-v.grad t i x)
  have gr (i : Fin d) : (fun x => g i x) =ᵐ[(M d).μ]
      fun x => h.grad t i x-v.grad t i x :=
    (he.2.1 i).coeFn_toLp
  have vr : v.raw t =ᵐ[(M d).μ] b t :=
    (v.represents t ht.le).symm.trans (ref.velocity t ht)
  have wr : (fun x => w x) =ᵐ[(M d).μ] fun x => h.raw t x-b t x := by
    filter_upwards [he.1,vr] with x hx hy
    rw [show w x=h.raw t x-v.raw t x from hx,hy]
  have gg (i : Fin d) : (fun x => g i x) =ᵐ[(M d).μ]
      fun x => h.grad t i x-dx (M d) (b t) i x := by
    filter_upwards [gr i,hgrad i] with x hx hy
    rw [hx,hy]
  have hu : MemLp (h.raw t) 2 (M d).μ :=
    (Lp.memLp (U t)).ae_eq (h.represents t ht.le)
  have hb : test (M d) (b t) := slice_test b ref.smooth ht
  have hp : test (M d) (p t) := slice_test p ref.pressureSmooth ht
  have divb := weakDiv_congr vr (v.divFree t ht.le)
  have divw := weakDiv_sub (h.raw t) (b t) hu (test_mem hb 2)
    (h.divFree t ht.le) divb
  have divW := weakDiv_congr wr.symm divw
  have rd := gradient_readout_of_weak d w g
    (weakGradient_congr d w g (fun x => h.raw t x-v.raw t x)
      (fun i x => h.grad t i x-v.grad t i x) he.1 gr he.2.2)
  have sk := O3PeriodicTransportSkew.vector_transport_skew d w w g rd divW (b t) hb
  have skEq : (fun x => ∑ i : Fin d,w x i*
      (⟪g i x,b t x⟫_ℝ+⟪w x,dx (M d) (b t) i x⟫_ℝ)) =ᵐ[(M d).μ]
      (fun x => ∑ i : Fin d,(h.raw t x-b t x) i*
      (⟪h.grad t i x-dx (M d) (b t) i x,b t x⟫_ℝ+
        ⟪h.raw t x-b t x,dx (M d) (b t) i x⟫_ℝ)) := by
    filter_upwards [wr,ae_all_iff.mpr gg] with x hx hy
    simp only [hx,hy]
  have H := signed_slice nu (h.raw t) (b t) (fun x => deriv (fun s => b s x) t)
    (h.grad t) (p t) hu hg.1 hb hp (h.divFree t ht.le) divw hg.2
    (ref.momentum t ht) ⟨sk.1.congr skEq,(integral_congr_ae skEq).symm.trans sk.2⟩
  have rel : (∫ x,∑ i : Fin d,(h.raw t x-b t x) i*
      ⟪h.grad t i x-dx (M d) (b t) i x,b t x⟫_ℝ ∂(M d).μ) =
      relativeWork (M d) h v t := by
    unfold relativeWork relativeDensity
    apply integral_congr_ae
    filter_upwards [vr,ae_all_iff.mpr hgrad] with x hx hy
    simp only [hx,hy]
  have cross : (∫ x,∑ i : Fin d,⟪h.grad t i x,dx (M d) (b t) i x⟫_ℝ ∂(M d).μ) =
      gradientCross (M d) h.grad v.grad t := by
    unfold gradientCross
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr hgrad] with x hx
    simp only [hx]
  unfold signedRate work momentumDensity
  rw [← rel,← cross]
  exact H

/-- The self-cross identity gives kinetic energy equality for the
reference. This is derived from the two original physical pairings,
rather than added as another assumption to the comparison. -/
theorem reference_energy_of_classical (hnu : 0 < nu)
    (b : Velocity (d:=d) (Ω:=Torus d)) (p : ℝ → Torus d → ℝ)
    (ref : ClassicalReadout v b p) :
    ReferenceEnergy (M d) v := by
  have zeroDensity (t : ℝ) :
      relativeDensity (M d) v v t = fun _ => 0 := by
    funext x
    simp [relativeDensity]
  have zeroWork (t : ℝ) : relativeWork (M d) v v t=0 := by
    unfold relativeWork
    rw [zeroDensity]
    simp
  have sp : SpatialEstimate (M d) v v 0 (fun _ => 0) := by
    apply Filter.Eventually.of_forall
    intro t
    rw [zeroDensity,zeroWork]
    simp
  have cross := cross_of_positive_windows (M d) v v hnu 0 (fun _ => 0)
    (fun _ _ => le_rfl) (fun _ _ => integrableOn_zero) sp b
    (periodic_positive_boundary d hnu v v b ref.smooth ref.solenoidal ref.velocity)
    (positive_cancellation v v b p ref)
  intro t ht
  have H := cross t ht
  have same (r : ℝ) : gradientCross (M d) v.grad v.grad r=dissip (M d) v.grad r := by
    simp only [gradientCross,dissip,real_inner_self_eq_norm_sq]
  simp only [real_inner_self_eq_norm_sq,zeroWork,integral_zero,sub_zero,same] at H
  linarith only [H]

/-- Every positive-time periodic classical slice is bounded, because
the actual spatial domain is compact. A single time-zero exceptional
slice is harmless for the time integral. -/
theorem reference_bounded
    (b : Velocity (d:=d) (Ω:=Torus d)) (p : ℝ → Torus d → ℝ)
    (ref : ClassicalReadout v b p) :
    ∀ᵐ r ∂volume.restrict (Ici 0), MemLp (fun x => V r x) ∞ (M d).μ := by
  have pos : ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), 0<r := by
    rw [ae_iff]
    have eq : {r : ℝ | ¬ 0<r}=Iic 0 := by ext r; simp
    rw [eq,Measure.restrict_apply measurableSet_Iic]
    have he : Iic (0:ℝ) ∩ Ici 0 = ({0}:Set ℝ) := by
      ext r
      simp only [mem_inter_iff,mem_Iic,mem_Ici,mem_singleton_iff]
      exact ⟨fun h => le_antisymm h.1 h.2,fun h => h ▸ ⟨le_rfl,le_rfl⟩⟩
    rw [he,measure_singleton]
  filter_upwards [pos] with t ht
  exact (test_mem (slice_test b ref.smooth ht) ∞).ae_eq
    (ref.velocity t ht).symm

end Path

/-- All periodic physical cross-testing and comparison are assembled
on the genuine reference energy witness. Only the native graph's
realization as that witness and the finite midpoint charge remain
as inputs; no signed-rate, spatial bound, cross identity or kinetic
energy equality premise is supplied. -/
theorem periodic_same_path_of_classical (n : ℕ) {nu : ℝ} (hnu : 0<nu)
    {a : Field (M (n+2))} {U V : ℝ → Field (M (n+2))}
    (h : Witness (M (n+2)) nu a U) (v : Witness (M (n+2)) nu a V)
    (b : Velocity (d:=n+2) (Ω:=Torus (n+2)))
    (p : ℝ → Torus (n+2) → ℝ) (ref : ClassicalReadout v b p)
    (F : ℝ → ℝ) (Fpos : ∀ t, 0≤t → 0≤F t)
    (Fint : ∀ T, 0≤T → IntegrableOn F (Icc 0 T))
    (midpoint : ∀ᵐ r ∂volume.restrict (Ici 0),
      DimensionalGGHMMSM.torusSq (n+2) (n+1) (V r) ≠ ⊤ ∧
        (DimensionalGGHMMSM.torusSq (n+2) (n+1) (V r)).toReal^2=F r) :
    (∀ t, 0≤t → U t=V t) ∧ ReferenceEnergy (M (n+2)) v := by
  let d := n+2
  obtain ⟨K,hK,cal⟩ := O3NativeProductSlices.periodic_calibration n
  have prod := O3NativeProductSlices.products_of_calibration (M d) h v
    (periodicCover d) (fun _ => inferInstance)
    (DimensionalGGHMMSM.torusSq d 1) (DimensionalGGHMMSM.torusSq d (n+1))
    K hK cal F (reference_bounded v b p ref) midpoint
  have space := O3PhysicalProductWork.spatialEstimate_of_products (M d) h v
    K.toReal ENNReal.toReal_nonneg F prod
  have cross := cross_of_positive_windows (M d) h v hnu
    ((d:ℝ)*Real.sqrt K.toReal) F Fpos Fint space b
    (periodic_positive_boundary d hnu h v b ref.smooth ref.solenoidal ref.velocity)
    (positive_cancellation h v b p ref)
  have energy := reference_energy_of_classical v hnu b p ref
  exact ⟨same_path_of_cross_and_midpoint (M d) h v hnu
    ((d:ℝ)*Real.sqrt K.toReal) F Fpos Fint energy cross space,energy⟩

#check @periodic_same_path_of_classical
#check @reference_energy_of_classical
#check @positive_cancellation
#check @derivative_test
#check @self_transport_zero
#check @laplace_pairing
#check @signed_slice
end
end AttackOnStokes.Bridges.O3PeriodicSignedRate
