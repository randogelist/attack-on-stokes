import Spine.Bridges.O3EuclideanWeakTests
import Spine.Bridges.O3CrossBoundaryLimit
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# O3.4: Euclidean signed slice with the original weak gradient

Extend the pressure and viscous tests through expanding compact
cutoffs. The signed momentum identity now requires only the actual
classical reference's finite L² jets, bounded first derivatives,
and the weak H¹ transport cancellation.

In particular, no compact support of the pressure or reference is
assumed. The pressure must still have a finite-energy representative;
adding an arbitrary spatial constant is not used in that hypothesis.
The native reference must supply these jets and the transport step.
Uncompiled source candidate.
-/
namespace AttackOnStokes.Bridges.O3EuclideanSignedSlice

open MeasureTheory Set Filter Function
open scoped ENNReal InnerProductSpace ContDiff Topology BigOperators
open D3_QFB.EnergyPath O3EuclideanCurlCore O3EuclideanWeakTests

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {d : ℕ}
private abbrev M (d : ℕ) := euclidean d
abbrev Raw {d : ℕ} := Vec d → Vec d
abbrev Grad {d : ℕ} := Fin d → Vec d → Vec d

/-- The spatial regularity actually needed by the whole-space
cancellation. None of these requirements is placed on the weak path. -/
structure ClassicalJets (b : Raw (d:=d)) : Prop where
  smooth : ContDiff ℝ ∞ b
  value : MemLp b 2 volume
  first : ∀ i,MemLp (dx (M d) b i) 2 volume
  second : ∀ i j,MemLp (dx (M d) (dx (M d) b i) j) 2 volume
  boundedValue : MemLp b ∞ volume
  boundedFirst : ∀ i,MemLp (dx (M d) b i) ∞ volume

private theorem inner_integrable {u v : Raw (d:=d)}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun x => ⟪u x,v x⟫_ℝ) volume :=
  (hu.norm.integrable_mul hv.norm).mono'
    (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (.of_forall fun x => norm_inner_le_norm _ _)

private theorem coord_mem {u : Raw (d:=d)} (hu : MemLp u 2 volume) (i : Fin d) :
    MemLp (fun x => u x i) 2 volume :=
  hu.continuousLinearMap_comp (EuclideanSpace.proj i)

def transportDensity (a u : Raw (d:=d)) (g : Grad (d:=d)) (x : Vec d) : ℝ :=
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
    (hu : MemLp u 2 volume) {p : Vec d → ℝ} (hp : SmoothH1 p) :
    Integrable (fun x => ∑ i : Fin d,u x i*dx (M d) p i x) volume :=
  integrable_finsetSum Finset.univ (fun i _ =>
    (coord_mem hu i).integrable_mul (hp.gradient i))

private theorem compact_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec d → F} (hf : test (M d) f) : ContDiff ℝ ∞ f := by
  simpa only [M,euclidean,zero_add] using hf.2 0

private theorem compact_H1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec d → F} (hf : test (M d) f) : SmoothH1 f := by
  have sm := compact_smooth hf
  refine ⟨sm,sm.continuous.memLp_of_hasCompactSupport hf.1,?_⟩
  intro i
  rw [show dx (M d) f i=(fun x => fderiv ℝ f x (coordinateVector i)) from
    funext (dx_eq_fderiv f sm i)]
  exact ((sm.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hf.1.fderiv_apply ℝ (coordinateVector i))

theorem weakDiv_sub (u v : Raw (d:=d))
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (du : weakDiv (M d) u) (dv : weakDiv (M d) v) :
    weakDiv (M d) (fun x => u x-v x) := by
  intro p hp
  have hp' := compact_H1 hp
  have h := integral_sub (div_term_integrable hu hp') (div_term_integrable hv hp')
  calc
    _ = ∫ x, (∑ i : Fin d,u x i*dx (M d) p i x)-
        (∑ i : Fin d,v x i*dx (M d) p i x) := by
      apply integral_congr_ae
      exact .of_forall fun x => by
        simp only [PiLp.sub_apply,sub_mul,Finset.sum_sub_distrib]
    _ = 0 := by rw [h,du p hp,dv p hp,sub_zero]

theorem weakDiv_congr {u v : Raw (d:=d)} (he : u=ᵐ[volume] v)
    (h : weakDiv (M d) u) : weakDiv (M d) v := by
  intro p hp
  rw [← h p hp]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

private theorem self_dx {b : Raw (d:=d)} (hb : ClassicalJets b)
    (i : Fin d) (x : Vec d) :
    dx (M d) (fun y => ⟪b y,b y⟫_ℝ) i x=2*⟪b x,dx (M d) b i x⟫_ℝ := by
  rw [dx_eq_fderiv _ (hb.smooth.inner ℝ hb.smooth),
    fderiv_inner_apply ℝ (hb.smooth.differentiable (by simp) x)
      (hb.smooth.differentiable (by simp) x),← dx_eq_fderiv _ hb.smooth,
    real_inner_comm (dx (M d) b i x)]
  ring

/-- The test |b|² is in H¹ because the reference is in L²∩L∞
with first derivatives in L². No L∞ norm of the weak field occurs. -/
theorem self_H1 {b : Raw (d:=d)} (hb : ClassicalJets b) :
    SmoothH1 (fun x => ⟪b x,b x⟫_ℝ) := by
  have hprod : MemLp (fun x => ‖b x‖*‖b x‖) 2 volume :=
    hb.boundedValue.norm.mul' hb.value.norm
  refine ⟨hb.smooth.inner ℝ hb.smooth,
    hprod.mono' (hb.value.aestronglyMeasurable.inner hb.value.aestronglyMeasurable)
      (.of_forall fun x => norm_inner_le_norm _ _),?_⟩
  intro i
  have hprod' : MemLp (fun x => ‖b x‖*‖dx (M d) b i x‖) 2 volume :=
    (hb.first i).norm.mul' hb.boundedValue.norm
  apply (hprod'.const_mul 2).mono'
    (smooth_dx (hb.smooth.inner ℝ hb.smooth) i).continuous.aestronglyMeasurable
  exact .of_forall fun x => by
    rw [self_dx hb i x,norm_mul,show ‖(2:ℝ)‖=2 by norm_num]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num)

/-- A weakly solenoidal error annihilates the classical reference
self-transport using the whole-space H¹ test extension. -/
theorem self_transport_zero (w b : Raw (d:=d))
    (hw : MemLp w 2 volume) (hb : ClassicalJets b) (div : weakDiv (M d) w) :
    (∫ x,transportDensity w b (fun i => dx (M d) b i) x)=0 := by
  have H := weakDiv_smooth w hw div (fun x => ⟪b x,b x⟫_ℝ) (self_H1 hb)
  have he : (∫ x, ∑ i : Fin d,w x i*
      dx (M d) (fun y => ⟪b y,b y⟫_ℝ) i x) =
      2*(∫ x,transportDensity w b (fun i => dx (M d) b i) x) := by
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

/-- Viscosity is paired against the original weak gradient using
the classical first derivative as a smooth H¹ vector test. -/
theorem laplace_pairing (u b : Raw (d:=d)) (g : Grad (d:=d))
    (hu : MemLp u 2 volume) (hg : ∀ i,MemLp (g i) 2 volume)
    (hb : ClassicalJets b) (weak : weakGradient (M d) u g) :
    (∫ x,∑ i : Fin d,⟪u x,dx (M d) (dx (M d) b i) i x⟫_ℝ) =
      -(∫ x,∑ i : Fin d,⟪g i x,dx (M d) b i x⟫_ℝ) := by
  rw [integral_finsetSum Finset.univ (fun i _ => inner_integrable hu (hb.second i i)),
    integral_finsetSum Finset.univ (fun i _ => inner_integrable (hg i) (hb.first i)),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have H := weakGradient_smooth u g hu hg weak i (dx (M d) b i)
    ⟨smooth_dx hb.smooth i,hb.first i,hb.second i⟩
  linarith only [H]

/-- The pressure and viscosity contributions are now derived.
Only the genuine weak H¹ transport skew identity remains as the
nonlinear spatial cancellation premise. -/
theorem signed_slice (nu : ℝ) (u b bt : Raw (d:=d))
    (g : Grad (d:=d)) (p : Vec d → ℝ)
    (hu : MemLp u 2 (M d).μ) (hg : ∀ i, MemLp (g i) 2 (M d).μ)
    (hb : ClassicalJets b) (hp : SmoothH1 p)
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
  have hB := hb.value
  have hW : MemLp w 2 (M d).μ := hu.sub hB
  have hD (i : Fin d) := hb.first i
  have iA : Integrable A (M d).μ :=
    transport_integrable w w D hW hW hb.boundedFirst
  have iB : Integrable B (M d).μ :=
    transport_integrable w b D hW hB hb.boundedFirst
  have iP : Integrable P (M d).μ := div_term_integrable hu hp
  have iL : Integrable L (M d).μ := integrable_finsetSum Finset.univ
    (fun i _ => inner_integrable hu ((hb.second i) i))
  have iJ : Integrable J (M d).μ := integrable_finsetSum Finset.univ
    (fun i _ => inner_integrable (hg i) (hb.first i))
  have eSkew (x : Vec d) :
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
  have eB : (∫ x,B x ∂(M d).μ)=0 := self_transport_zero w b hW hb divw
  have eP : (∫ x,P x ∂(M d).μ)=0 := weakDiv_smooth u hu divu p hp
  have eL : (∫ x,L x ∂(M d).μ)=-(∫ x,J x ∂(M d).μ) :=
    laplace_pairing u b g hu hg hb weak
  have e (x : Vec d) :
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
#check @self_H1
#check @self_transport_zero
#check @laplace_pairing
#check @signed_slice
end
end AttackOnStokes.Bridges.O3EuclideanSignedSlice
