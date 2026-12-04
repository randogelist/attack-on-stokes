import Spine.Bridges.O3EuclideanH1Tests

/-!
# O3.4: Euclidean weak H¹ transport skewness

The only weak-divergence tests are smooth H¹ scalar products of
a Schwartz approximation with the classical reference. The
expanding-cutoff extension has already justified these tests.
Their derivative pairings converge by L² continuity against
the original advector multiplied by bounded reference jets.

Neither weak field is differentiated classically. The limit
uses the original supplied gradient. The resulting signed
slice is connected to the two original physical witnesses.

Uncompiled source candidate.
-/
namespace AttackOnStokes.Bridges.O3EuclideanTransportSkew

open MeasureTheory Set Filter Function
open scoped ENNReal InnerProductSpace ContDiff Topology BigOperators
open D3_QFB.EnergyPath
open O3EuclideanCurlCore O3EuclideanSignedSlice
open O3EuclideanH1Tests O3BesselJetReadout O3WeightedCompactCore

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {d : ℕ}

private theorem inner_mem {f b : Vec d → Vec d}
    (hf : MemLp f 2 volume) (hb : MemLp b ∞ volume) :
    MemLp (fun x => ⟪f x,b x⟫_ℝ) 2 volume :=
  (hb.norm.mul' hf.norm).mono'
    (hf.aestronglyMeasurable.inner hb.aestronglyMeasurable)
    (.of_forall fun x => norm_inner_le_norm _ _)

private theorem dx_inner (f b : Vec d → Vec d)
    (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b) (i : Fin d) (x : Vec d) :
    dx (euclidean d) (fun y => ⟪f y,b y⟫_ℝ) i x =
      ⟪dx (euclidean d) f i x,b x⟫_ℝ+
        ⟪f x,dx (euclidean d) b i x⟫_ℝ := by
  rw [dx_eq_fderiv _ (hf.inner ℝ hb),
    fderiv_inner_apply ℝ (hf.differentiable (by simp) x)
      (hb.differentiable (by simp) x),
    dx_eq_fderiv _ hf,dx_eq_fderiv _ hb,add_comm]

/-- Every approximate product is an actual smooth finite-energy
scalar divergence test, even when the reference is not compact. -/
theorem product_H1 (f : RTest d) (b : Vec d → Vec d) (hb : ClassicalJets b) :
    O3EuclideanWeakTests.SmoothH1 (fun x => ⟪f x,b x⟫_ℝ) := by
  have hf : MemLp (fun x => f x) 2 volume := f.memLp 2 volume
  have hd (i : Fin d) : MemLp (dx (euclidean d) f i) 2 volume := by
    rw [← funext (realJet_dx i f)]
    exact (realJet (some i) f).memLp 2 volume
  refine ⟨(f.smooth ⊤).inner ℝ hb.smooth,inner_mem hf hb.boundedValue,?_⟩
  intro i
  rw [show dx (euclidean d) (fun x => ⟪f x,b x⟫_ℝ) i =
    (fun x => ⟪dx (euclidean d) f i x,b x⟫_ℝ+
      ⟪f x,dx (euclidean d) b i x⟫_ℝ) from
        funext (dx_inner f b (f.smooth ⊤) hb.smooth i)]
  exact (inner_mem (hd i) hb.boundedValue).add (inner_mem hf (hb.boundedFirst i))

private theorem weight_mem (a : Field (euclidean d)) (i : Fin d)
    (b : Vec d → Vec d) (hb : MemLp b ∞ volume) :
    MemLp (fun x => a x i • b x) 2 volume := by
  have ha : MemLp (fun x => a x i) 2 volume :=
    (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ).comp_memLp (Lp.memLp a)
  exact hb.smul ha

private def weight (a : Field (euclidean d)) (i : Fin d)
    (b : Vec d → Vec d) (hb : MemLp b ∞ volume) : Field (euclidean d) :=
  (weight_mem a i b hb).toLp (fun x => a x i • b x)

/-- Keep the physical integrability evidence when reading a
continuous Hilbert pairing against a literal representative. -/
private theorem pairing (a : Field (euclidean d)) (i : Fin d)
    (b : Vec d → Vec d) (hb : MemLp b ∞ volume)
    (q : Field (euclidean d)) (f : Vec d → Vec d)
    (hq : (fun x => q x)=ᵐ[volume] f) :
    Integrable (fun x => a x i*⟪f x,b x⟫_ℝ) volume ∧
      ⟪weight a i b hb,q⟫_ℝ=(∫ x,a x i*⟪f x,b x⟫_ℝ) := by
  let W := weight a i b hb
  have he : (fun x => ⟪W x,q x⟫_ℝ)=ᵐ[volume]
      (fun x => a x i*⟪f x,b x⟫_ℝ) := by
    filter_upwards [(weight_mem a i b hb).coeFn_toLp,hq] with x hw hx
    rw [show W x=a x i • b x from hw,hx,
      real_inner_smul_left,real_inner_comm (b x) (f x)]
  have hw := (Lp.memLp W).norm.integrable_mul (Lp.memLp q).norm
  have hi : Integrable (fun x => ⟪W x,q x⟫_ℝ) volume :=
    hw.mono' ((Lp.aestronglyMeasurable W).inner (Lp.aestronglyMeasurable q))
      (.of_forall fun x => norm_inner_le_norm _ _)
  exact ⟨hi.congr he,by rw [MeasureTheory.L2.inner_def]; exact integral_congr_ae he⟩

/-- The actual L² transporting field annihilates the derivative
of the product of a weak H¹ field and a smooth bounded reference.
The transporting field itself need only be weakly solenoidal. -/
theorem vector_transport_skew (a w : Field (euclidean d))
    (G : Fin d → Field (euclidean d))
    (raw : Vec d → Vec d) (g : Fin d → Vec d → Vec d)
    (hw : (fun x => w x)=ᵐ[volume] raw)
    (hg : ∀ i,(fun x => G i x)=ᵐ[volume] g i)
    (weak : weakGradient (euclidean d) raw g)
    (divfree : weakDiv (euclidean d) (fun x => a x))
    (b : Vec d → Vec d) (hb : ClassicalJets b) :
    Integrable (fun x => ∑ i : Fin d,
      a x i*(⟪G i x,b x⟫_ℝ+⟪w x,dx (euclidean d) b i x⟫_ℝ)) volume ∧
    (∫ x,∑ i : Fin d,
      a x i*(⟪G i x,b x⟫_ℝ+⟪w x,dx (euclidean d) b i x⟫_ℝ))=0 := by
  obtain ⟨f,lim⟩ := approx_of_weakGradient d w G raw g hw hg weak
  let A (i : Fin d) := weight a i b hb.boundedValue
  let B (i : Fin d) := weight a i (dx (euclidean d) b i) (hb.boundedFirst i)
  let q (j : Option (Fin d)) (n : ℕ) := (realJet j (f n)).toLp 2 volume
  let term (i : Fin d) (n : ℕ) :=
    ⟪A i,q (some i) n⟫_ℝ+⟪B i,q none n⟫_ℝ
  let target (i : Fin d) := ⟪A i,G i⟫_ℝ+⟪B i,w⟫_ℝ
  have cont (i : Fin d) : Tendsto (term i) atTop (𝓝 (target i)) :=
    (((innerSL ℝ (A i)).continuous.tendsto _).comp (lim (some i))).add
      (((innerSL ℝ (B i)).continuous.tendsto _).comp (lim none))
  have read (j : Option (Fin d)) (n : ℕ) :
      (fun x => q j n x)=ᵐ[volume] fun x => realJet j (f n) x :=
    (realJet j (f n)).coeFn_toLp 2 volume
  have zero (n : ℕ) : (∑ i : Fin d,term i n)=0 := by
    have H (i : Fin d) := pairing a i b hb.boundedValue (q (some i) n)
      (fun x => realJet (some i) (f n) x) (read (some i) n)
    have J (i : Fin d) := pairing a i (dx (euclidean d) b i) (hb.boundedFirst i)
      (q none n) (fun x => f n x) (read none n)
    calc
      _ = ∑ i : Fin d,∫ x,
          a x i*⟪realJet (some i) (f n) x,b x⟫_ℝ+
            a x i*⟪f n x,dx (euclidean d) b i x⟫_ℝ := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [term,A,B]
        rw [(H i).2,(J i).2,integral_add (H i).1 (J i).1]
      _ = ∫ x,∑ i : Fin d,
          (a x i*⟪realJet (some i) (f n) x,b x⟫_ℝ+
            a x i*⟪f n x,dx (euclidean d) b i x⟫_ℝ) :=
        (integral_finsetSum Finset.univ (fun i _ => (H i).1.add (J i).1)).symm
      _ = ∫ x,∑ i : Fin d,a x i*dx (euclidean d) (fun y => ⟪f n y,b y⟫_ℝ) i x := by
        apply integral_congr_ae
        exact .of_forall fun x => Finset.sum_congr rfl fun i _ => by
          rw [realJet_dx,dx_inner _ _ ((f n).smooth ⊤) hb.smooth,mul_add]
      _ = 0 := O3EuclideanWeakTests.weakDiv_smooth (fun x => a x)
        (Lp.memLp a) divfree _ (product_H1 (f n) b hb)
  have L := tendsto_finsetSum Finset.univ (fun i _ => cont i)
  have L0 : Tendsto (fun n => ∑ i : Fin d,term i n) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.congr (fun n => (zero n).symm)
  have hzero := tendsto_nhds_unique L L0
  have H (i : Fin d) := pairing a i b hb.boundedValue (G i)
    (fun x => G i x) Filter.EventuallyEq.rfl
  have J (i : Fin d) := pairing a i (dx (euclidean d) b i) (hb.boundedFirst i)
    w (fun x => w x) Filter.EventuallyEq.rfl
  have hint : Integrable (fun x => ∑ i : Fin d,
      (a x i*⟪G i x,b x⟫_ℝ+a x i*⟪w x,dx (euclidean d) b i x⟫_ℝ)) volume :=
    integrable_finsetSum Finset.univ (fun i _ => (H i).1.add (J i).1)
  refine ⟨by simpa only [mul_add] using hint,?_⟩
  simp only [mul_add]
  rw [integral_finsetSum Finset.univ (fun i _ => (H i).1.add (J i).1)]
  have E : (∑ i : Fin d,∫ x,
      a x i*⟪G i x,b x⟫_ℝ+a x i*⟪w x,dx (euclidean d) b i x⟫_ℝ)=
      ∑ i : Fin d,target i := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [target,A,B]
    rw [integral_add (H i).1 (J i).1,(H i).2,(J i).2]
  rw [E]
  exact hzero

section Path

variable {nu : ℝ} {a : Field (euclidean d)} {U V : ℝ → Field (euclidean d)}
variable (h : Witness (euclidean d) nu a U) (v : Witness (euclidean d) nu a V)

/-- The reference readout required by the Euclidean signed comparison.
All spatial integrability belongs to the smooth reference, not the
original energy solution. The gradient identification is only a.e.
in positive time. -/
structure ClassicalReadout (b : Velocity (d:=d) (Ω:=Vec d))
    (p : ℝ → Vec d → ℝ) : Prop where
  velocity : ∀ t,0<t → (fun x => V t x)=ᵐ[volume] b t
  jets : ∀ t,0<t → ClassicalJets (b t)
  pressure : ∀ t,0<t → O3EuclideanWeakTests.SmoothH1 (p t)
  gradient : ∀ᵐ t ∂volume.restrict (Ioi 0),
    ∀ i,v.grad t i=ᵐ[volume] dx (euclidean d) (b t) i
  momentum : ∀ t,0<t → ∀ x,
    deriv (fun s => b s x) t+(∑ i : Fin d,b t x i • dx (euclidean d) (b t) i x)+
      (∑ i : Fin d,dx (euclidean d) (p t) i x • EuclideanSpace.single i 1) =
      nu • (∑ i : Fin d,dx (euclidean d) (dx (euclidean d) (b t) i) i x)

/-- Signed rate of the two literal energy witnesses. The Euclidean
transport identity is supplied by the actual weak gradient, not
assumed as another path property. -/
theorem positive_cancellation (b : Velocity (d:=d) (Ω:=Vec d))
    (p : ℝ → Vec d → ℝ) (ref : ClassicalReadout v b p) :
    O3CrossBoundaryLimit.PositiveCancellation (euclidean d) h v b := by
  let M := euclidean d
  have sub : volume.restrict (Ioi (0:ℝ)) ≤ volume.restrict (Ici 0) :=
    Measure.restrict_mono Ioi_subset_Ici_self le_rfl
  filter_upwards [ae_mono sub h.gradient,
    ae_mono sub (O3ErrorGradient.original_error_gradient M
      (O3TestGeometry.euclideanCover d) h v),
    ref.gradient,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))]
    with t hg he hgrad ht
  let w := U t-V t
  let G : Fin d → Field M :=
    fun i => (he.2.1 i).toLp (fun x => h.grad t i x-v.grad t i x)
  have gr (i : Fin d) : (fun x => G i x)=ᵐ[volume]
      fun x => h.grad t i x-v.grad t i x := (he.2.1 i).coeFn_toLp
  have vr : v.raw t=ᵐ[volume] b t :=
    (v.represents t ht.le).symm.trans (ref.velocity t ht)
  have wr : (fun x => w x)=ᵐ[volume] fun x => h.raw t x-b t x := by
    filter_upwards [he.1,vr] with x hx hy
    rw [show w x=h.raw t x-v.raw t x from hx,hy]
  have gg (i : Fin d) : (fun x => G i x)=ᵐ[volume]
      fun x => h.grad t i x-dx M (b t) i x := by
    filter_upwards [gr i,hgrad i] with x hx hy
    rw [hx,hy]
  have hu : MemLp (h.raw t) 2 volume := (Lp.memLp (U t)).ae_eq (h.represents t ht.le)
  have hb := ref.jets t ht
  have divb := weakDiv_congr vr (v.divFree t ht.le)
  have divw := weakDiv_sub (h.raw t) (b t) hu hb.value (h.divFree t ht.le) divb
  have divW := weakDiv_congr wr.symm divw
  have sk := vector_transport_skew w w G (fun x => h.raw t x-v.raw t x)
    (fun i x => h.grad t i x-v.grad t i x) he.1 gr he.2.2 divW (b t) hb
  have skEq : (fun x => ∑ i : Fin d,w x i*
      (⟪G i x,b t x⟫_ℝ+⟪w x,dx M (b t) i x⟫_ℝ))=ᵐ[volume]
      (fun x => ∑ i : Fin d,(h.raw t x-b t x) i*
      (⟪h.grad t i x-dx M (b t) i x,b t x⟫_ℝ+
        ⟪h.raw t x-b t x,dx M (b t) i x⟫_ℝ)) := by
    filter_upwards [wr,ae_all_iff.mpr gg] with x hx hy
    simp only [hx,hy]
  have H := signed_slice nu (h.raw t) (b t) (fun x => deriv (fun s => b s x) t)
    (h.grad t) (p t) hu hg.1 hb (ref.pressure t ht)
    (h.divFree t ht.le) divw hg.2 (ref.momentum t ht)
    ⟨sk.1.congr skEq,(integral_congr_ae skEq).symm.trans sk.2⟩
  have rel : (∫ x,∑ i : Fin d,(h.raw t x-b t x) i*
      ⟪h.grad t i x-dx M (b t) i x,b t x⟫_ℝ)=O3CrossEnergy.relativeWork M h v t := by
    unfold O3CrossEnergy.relativeWork O3CrossEnergy.relativeDensity
    apply integral_congr_ae
    filter_upwards [vr,ae_all_iff.mpr hgrad] with x hx hy
    simp only [hx,hy]
  have cross : (∫ x,∑ i : Fin d,⟪h.grad t i x,dx M (b t) i x⟫_ℝ)=
      O3CrossEnergy.gradientCross M h.grad v.grad t := by
    unfold O3CrossEnergy.gradientCross
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr hgrad] with x hx
    simp only [hx]
  unfold O3CrossBoundaryLimit.signedRate O3MomentumLocalization.work
    O3MomentumLocalization.momentumDensity
  rw [← rel,← cross]
  exact H

end Path

#check @product_H1
#check @vector_transport_skew
#check @positive_cancellation
end
end AttackOnStokes.Bridges.O3EuclideanTransportSkew
