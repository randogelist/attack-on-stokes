import Spine.Bridges.O3ErrorGradient
import Spine.Bridges.O3PhysicalProductWork

/-!
# O3.4: native mixed-product comparison on the original energy paths

The domain estimates are assembled on the literal raw velocity and
gradient of the error. Both physical charges are checked finite before
their conversion from ENNReal. Reference midpoint finiteness and
boundedness at almost every positive time are the remaining slice
inputs from the native graph realization.

The cross-test identity and reference energy equality are independent
obligations. Uncompiled source candidate.
-/
namespace AttackOnStokes.Bridges.O3NativeProductSlices

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace BigOperators
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
open O3PhysicalProductWork O3CrossEnergy O3TestGeometry

noncomputable section
set_option autoImplicit false

section Calibration
variable {d : ℕ} {Omega : Type*} [MeasurableSpace Omega] [TopologicalSpace Omega]
    (M : Space d Omega)

def MeanZero (u : Field M) : Prop :=
  M.zeroMean=true → (∫ x, u x ∂M.μ)=0

/-- Domain-specific physical product and gradient calibration. -/
structure Calibration (charge mid : Field M → ℝ≥0∞) (K : ℝ≥0∞) : Prop where
  product : ∀ w v : Field M, MeanZero M w → MeanZero M v →
    MemLp (fun x => v x) ∞ M.μ →
      MemLp (fun x => ‖w x‖*‖v x‖) 2 M.μ ∧
        ENNReal.ofReal (productEnergy M.μ (fun x => w x) (fun x => v x)) ≤
          K*charge w*mid v
  half : ∀ w : Field M, ∀ raw : Omega → Vec d,
    ∀ g : Fin d → Omega → Vec d, ∀ G : Fin d → Field M,
    MeanZero M w → ((fun x => w x) =ᵐ[M.μ] raw) →
    (∀ i, (fun x => G i x) =ᵐ[M.μ] g i) → weakGradient M raw g →
    (charge w)^2 ≤ ENNReal.ofReal (‖w‖^2)*
      ENNReal.ofReal (∫ x, ∑ i, ‖g i x‖^2 ∂M.μ)

variable {nu : ℝ} {a : Field M} {U V : ℝ → Field M}
variable (h : Witness M nu a U) (v : Witness M nu a V)

theorem mean_of_path (r : ℝ) (hr : 0 ≤ r) : MeanZero M (U r) := by
  intro hm
  rw [integral_congr_ae (h.represents r hr)]
  exact h.mean hm r hr

theorem mean_of_error (finite : M.zeroMean=true → IsFiniteMeasure M.μ)
    (r : ℝ) (hr : 0 ≤ r) : MeanZero M (U r-V r) := by
  intro hm
  letI : IsFiniteMeasure M.μ := finite hm
  rw [integral_congr_ae (Lp.coeFn_sub (U r) (V r)),
    integral_sub ((Lp.memLp (U r)).integrable (by norm_num))
      ((Lp.memLp (V r)).integrable (by norm_num)),
    mean_of_path M h r hr hm,mean_of_path M v r hr hm,sub_zero]

/-- At each admissible time the ENNReal product and half-order bounds
become real finite-energy bounds without allowing infinity to disappear
through toReal. The difference is taken before the Fourier transform. -/
theorem products_of_calibration [T2Space Omega] [OpensMeasurableSpace Omega]
    [IsFiniteMeasureOnCompacts M.μ] (C : TranslationCover M)
    (finite : M.zeroMean=true → IsFiniteMeasure M.μ)
    (charge mid : Field M → ℝ≥0∞) (K : ℝ≥0∞) (hK : K≠⊤)
    (cal : Calibration M charge mid K) (F : ℝ → ℝ)
    (bounded : ∀ᵐ r ∂volume.restrict (Ici 0),
      MemLp (fun x => V r x) ∞ M.μ)
    (midpoint : ∀ᵐ r ∂volume.restrict (Ici 0),
      mid (V r) ≠ ⊤ ∧ (mid (V r)).toReal^2=F r) :
    ProductSlices M h v K.toReal F := by
  filter_upwards [O3ErrorGradient.original_error_gradient M C h v,bounded,midpoint,
    ae_restrict_mem (μ:=volume) (measurableSet_Ici (a:=(0:ℝ)))]
    with r hg hb hm hr
  let w := U r-V r
  let raw := fun x => h.raw r x-v.raw r x
  let g := fun i x => h.grad r i x-v.grad r i x
  let G : Fin d → Field M := fun i => (hg.2.1 i).toLp (g i)
  have hG (i : Fin d) : (fun x => G i x) =ᵐ[M.μ] g i :=
    (hg.2.1 i).coeFn_toLp
  have hw : (fun x => w x) =ᵐ[M.μ] raw := hg.1
  have hv : (fun x => V r x) =ᵐ[M.μ] v.raw r := v.represents r hr
  have mw : MeanZero M w := mean_of_error M h v finite r hr
  have mv : MeanZero M (V r) := mean_of_path M v r hr
  have hh := cal.half w raw g G mw hw hG hg.2.2
  have hh' : (charge w)^2 ≤ ENNReal.ofReal (‖w‖^2)*
      ENNReal.ofReal (gradientGap M h.grad v.grad r) := hh
  have ha : charge w≠⊤ := by
    intro ht
    rw [ht,ENNReal.top_pow (by decide : (2:ℕ)≠0)] at hh'
    exact (not_le_of_gt (show
      ENNReal.ofReal (‖w‖^2)*ENNReal.ofReal (gradientGap M h.grad v.grad r)<⊤
      by finiteness)) hh'
  obtain ⟨hp,hpbound⟩ := cal.product w (V r) mw mv hb
  have hp_eq : (fun x => ‖w x‖*‖V r x‖) =ᵐ[M.μ]
      fun x => ‖raw x‖*‖v.raw r x‖ := by
    filter_upwards [hw,hv] with x hx hy
    rw [hx,hy]
  have hE : productEnergy M.μ (fun x => w x) (fun x => V r x) =
      productEnergy M.μ raw (v.raw r) := by
    unfold productEnergy
    apply integral_congr_ae
    filter_upwards [hw,hv] with x hx hy
    rw [hx,hy]
  rw [hE] at hpbound
  have p := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hK ha) hm.1) hpbound
  have b := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hh'
  refine ⟨hp.ae_eq hp_eq,(charge w).toReal,(mid (V r)).toReal,
    ENNReal.toReal_nonneg,ENNReal.toReal_nonneg,?_,?_,hm.2⟩
  · simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (productEnergy_nonneg M.μ raw (v.raw r))] using p
  · simpa only [ENNReal.toReal_pow,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg ‖w‖),
      ENNReal.toReal_ofReal (gradientGap_nonneg M h.grad v.grad r)] using b

end Calibration

/-- Both domain-specific charges use the actual full physical
Plancherel convention. -/
theorem euclidean_calibration (n : ℕ) :
    ∃ K : ℝ≥0∞, K≠⊤ ∧
      Calibration (euclidean (n+2)) (wholeSq (n+2) 1) (wholeSq (n+2) (n+1)) K := by
  obtain ⟨K,hK,H⟩ := O3EuclideanVectorProduct.vector_product n
  refine ⟨K,hK,?_⟩
  constructor
  · intro w v _ _ hb
    exact H w v hb
  · intro w raw g G _ hw hG hg
    exact O3EuclideanVectorProduct.half_charge (n+2) w raw g G hw hG hg

/-- The actual physical paths agree once the native reference supplies
its bounded slices, calibrated midpoint action, energy equality and
cross testing. No spatial comparison premise remains. -/
theorem euclidean_same_path (n : ℕ) {nu : ℝ} (hnu : 0 < nu)
    {a : Field (euclidean (n+2))}
    {U V : ℝ → Field (euclidean (n+2))}
    (h : Witness (euclidean (n+2)) nu a U)
    (v : Witness (euclidean (n+2)) nu a V)
    (F : ℝ → ℝ)
    (Fpos : ∀ t, 0 ≤ t → 0 ≤ F t)
    (Fint : ∀ T, 0 ≤ T → IntegrableOn F (Icc 0 T))
    (bounded : ∀ᵐ r ∂volume.restrict (Ici 0),
      MemLp (fun x => V r x) ∞ volume)
    (midpoint : ∀ᵐ r ∂volume.restrict (Ici 0),
      wholeSq (n+2) (n+1) (V r) ≠ ⊤ ∧
        (wholeSq (n+2) (n+1) (V r)).toReal^2=F r)
    (strong : ReferenceEnergy (euclidean (n+2)) v)
    (cross : CrossIdentity (euclidean (n+2)) h v) :
    ∀ t, 0 ≤ t → U t = V t := by
  let M := euclidean (n+2)
  letI : SFinite M.μ := by
    change SFinite (volume : Measure (Vec (n+2)))
    infer_instance
  letI : IsFiniteMeasureOnCompacts M.μ := by
    change IsFiniteMeasureOnCompacts (volume : Measure (Vec (n+2)))
    infer_instance
  obtain ⟨K,hK,cal⟩ := euclidean_calibration n
  have vac : M.zeroMean=true → IsFiniteMeasure M.μ := by
    intro he
    change false=true at he
    cases he
  have ps := products_of_calibration M h v (euclideanCover (n+2)) vac
    (wholeSq (n+2) 1) (wholeSq (n+2) (n+1)) K hK cal F bounded midpoint
  exact same_path_of_products M h v hnu K.toReal ENNReal.toReal_nonneg F Fpos Fint
    strong cross ps

section Periodic
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance (d : ℕ) : IsFiniteMeasure (periodic d).μ := by
  change IsFiniteMeasure (volume : Measure (UnitAddTorus (Fin d)))
  infer_instance

theorem periodic_calibration (n : ℕ) :
    ∃ K : ℝ≥0∞, K≠⊤ ∧
      Calibration (periodic (n+2)) (torusSq (n+2) 1) (torusSq (n+2) (n+1)) K := by
  obtain ⟨K,hK,H⟩ := O3PeriodicVectorProduct.vector_product n
  let d := n+2
  refine ⟨K,hK,?_⟩
  constructor
  · intro w v hw hv hb
    have h0 := O3PeriodicVectorProduct.zero_mode d w (hw rfl)
    have h1 := O3PeriodicVectorProduct.zero_mode d v (hv rfl)
    apply H w v h0 h1
    intro i
    let L : Vec d →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin d => ℝ) i)
    exact (hb.continuousLinearMap_comp L).ae_eq
      (O3PeriodicVectorProduct.coordinate_ae d v i).symm
  · intro w raw g G mean hw hG hg
    have h0 := O3PeriodicVectorProduct.zero_mode d w (mean rfl)
    have read := O2PeriodicGradientReadout.gradient_readout_of_weak d w G
      (O2PeriodicGradientReadout.weakGradient_congr d w G raw g hw hG hg)
    have bound := O3PeriodicVectorProduct.half_charge d w G h0 read
    rw [O2PeriodicKineticCalibration.gradient_norm_readout G g hG] at bound
    exact bound

/-- The periodic physical comparison uses the original zero means
and weak gradients, including the product's unprojected zero mode. -/
theorem periodic_same_path (n : ℕ) {nu : ℝ} (hnu : 0 < nu)
    {a : Field (periodic (n+2))}
    {U V : ℝ → Field (periodic (n+2))}
    (h : Witness (periodic (n+2)) nu a U)
    (v : Witness (periodic (n+2)) nu a V)
    (F : ℝ → ℝ)
    (Fpos : ∀ t, 0 ≤ t → 0 ≤ F t)
    (Fint : ∀ T, 0 ≤ T → IntegrableOn F (Icc 0 T))
    (bounded : ∀ᵐ r ∂volume.restrict (Ici 0),
      MemLp (fun x => V r x) ∞ (periodic (n+2)).μ)
    (midpoint : ∀ᵐ r ∂volume.restrict (Ici 0),
      torusSq (n+2) (n+1) (V r) ≠ ⊤ ∧
        (torusSq (n+2) (n+1) (V r)).toReal^2=F r)
    (strong : ReferenceEnergy (periodic (n+2)) v)
    (cross : CrossIdentity (periodic (n+2)) h v) :
    ∀ t, 0 ≤ t → U t = V t := by
  obtain ⟨K,hK,cal⟩ := periodic_calibration n
  let M := periodic (n+2)
  letI : IsFiniteMeasure M.μ := by
    change IsFiniteMeasure (periodic (n+2)).μ
    infer_instance
  have ps := products_of_calibration M h v (periodicCover (n+2))
    (fun _ => inferInstance) (torusSq (n+2) 1) (torusSq (n+2) (n+1))
    K hK cal F bounded midpoint
  exact same_path_of_products M h v hnu K.toReal ENNReal.toReal_nonneg F Fpos Fint
    strong cross ps

end Periodic

#check @euclidean_same_path
#check @periodic_same_path
#check @products_of_calibration
#check @euclidean_calibration
#check @periodic_calibration
end
end AttackOnStokes.Bridges.O3NativeProductSlices
