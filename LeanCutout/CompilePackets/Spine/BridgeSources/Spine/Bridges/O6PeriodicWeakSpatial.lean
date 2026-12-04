import Spine.Bridges.O6PeriodicDissipation
import Spine.Bridges.O3TestGeometry
import ModifiedNSE.DimensionInitial
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# O6: converse physical Fourier-gradient readout

Prove the spatial distributional identity against *all* native smooth
periodic tests, not just individual characters. The native translation
chart is the same one used by ModifiedNSE's coordinate derivative.
The existing Fourier integration-by-parts theorem for a smooth scalar
test and the complex cross-Parseval identity give the converse to O2's
gradient readout. No approximation in an unverified test topology is
assumed.

The conclusion provides the physical weak-gradient classes on the
reached graph. The remaining witness obligations are joint measurable
representatives and the full spacetime momentum equation. No nonlinear
probability estimate or native compilation receipt is asserted.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AttackOnStokes.Bridges.O6PeriodicWeakSpatial

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace BigOperators ComplexConjugate
open D3_QFB.EnergyPath WeakQFDimensional
open O6PeriodicEnergyReadout O6PeriodicDissipation

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Torus (d : ℕ) := UnitAddTorus (Fin d)
abbrev Phys (d : ℕ) := D3_QFB.EnergyPath.periodic d
abbrev E (d : ℕ) := D3_QFB.EnergyPath.Field (Phys d)
abbrev Mode (d : ℕ) := Fin d → ℤ

private instance torusFinite (d : ℕ) : IsFiniteMeasure (Phys d).μ := by
  change IsFiniteMeasure (volume : Measure (Torus d))
  infer_instance

section Tests
variable (d : ℕ)

/-- Smoothness in the native translation charts gives smoothness of the
actual lift to the Euclidean cover. -/
theorem lift_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Torus d → F) (hf : test (Phys d) f) :
    ContDiff ℝ ∞ (fun z : Vec d => f (O3TestGeometry.quotientPoint d z)) := by
  let C := O3TestGeometry.periodicCover d
  have H := hf.2 (C.q 0)
  simpa only [C.translate_eq,zero_add,C,O3TestGeometry.periodicCover] using H

theorem test_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Torus d → F) (hf : test (Phys d) f) : Continuous f :=
  (O3TestGeometry.quotient_open d).isQuotientMap.continuous_iff.mpr
    (lift_smooth d f hf).continuous

/-- The spatial derivative in EnergyPath.dx is precisely the
coordinate derivative in the original ModifiedNSE physical model. -/
theorem scalar_dx_eq (f : Torus d → ℝ) (i : Fin d) (x : Torus d) :
    dx (Phys d) f i x = ModifiedNSE.Periodic.coordinateDerivative f i x := by
  unfold dx ModifiedNSE.Periodic.coordinateDerivative
  apply congrArg (fun h : ℝ → ℝ => deriv h 0)
  funext t
  apply congrArg f
  funext j
  change x j + (((t • EuclideanSpace.single i (1:ℝ) : Vec d) j : ℝ) :
    AddCircle (1:ℝ)) = Function.update x i (x i + (t : AddCircle (1:ℝ))) j
  by_cases hj : j=i
  · subst j
    simp [PiLp.smul_apply,EuclideanSpace.single_apply]
  · simp [PiLp.smul_apply,EuclideanSpace.single_apply,hj,Function.update_of_ne hj]

/-- Every spatial derivative of a native smooth test is continuous on
the actual compact torus. This uses the open quotient, not a choice of
a discontinuous representative. -/
theorem dx_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Torus d → F) (hf : test (Phys d) f) (i : Fin d) :
    Continuous (dx (Phys d) f i) := by
  let C := O3TestGeometry.periodicCover d
  let L : Vec d → F := fun z => f (C.q z)
  have hl : ContDiff ℝ ∞ L := lift_smooth d f hf
  let e : Vec d := EuclideanSpace.single i 1
  have read (z : Vec d) : dx (Phys d) f i (C.q z) = fderiv ℝ L z e := by
    have hg : HasDerivAt (fun t : ℝ => z+t • e) e 0 := by
      simpa only [zero_smul,add_zero] using
        ((hasDerivAt_id (0:ℝ)).smul_const e).const_add z
    have hd := ((hl.differentiable (by simp) z).hasFDerivAt).comp_hasDerivAt_of_eq hg
      (by simp)
    simpa only [dx,C.translate_eq,L,e,Function.comp_def] using hd.deriv
  apply C.openQuotient.isQuotientMap.continuous_iff.mpr
  have hc : Continuous (fun z : Vec d => fderiv ℝ L z e) :=
    (hl.continuous_fderiv (by simp)).clm_apply continuous_const
  convert hc using 1
  funext z
  exact read z

theorem component_test (f : Torus d → Vec d) (hf : test (Phys d) f) (j : Fin d) :
    test (Phys d) (fun x => f x j) := by
  refine ⟨HasCompactSupport.of_compactSpace _,?_⟩
  intro x
  exact (EuclideanSpace.proj j : Vec d →L[ℝ] ℝ).contDiff.comp (hf.2 x)

theorem component_dx (f : Torus d → Vec d) (hf : test (Phys d) f)
    (i j : Fin d) (x : Torus d) :
    dx (Phys d) (fun y => f y j) i x = (dx (Phys d) f i x) j := by
  have hc : ContDiff ℝ ∞
      (fun t : ℝ => f ((Phys d).translate x (t • EuclideanSpace.single i 1))) :=
    (hf.2 x).comp (contDiff_id.smul contDiff_const)
  have hd := (hc.differentiable (by simp) 0).hasDerivAt
  exact ((EuclideanSpace.proj j : Vec d →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt hd).deriv

def scalarCoeff (f : Torus d → ℝ) (k : Mode d) : ℂ :=
  UnitAddTorus.mFourierCoeff (fun x => (f x : ℂ)) k

def sigma (i : Fin d) (k : Mode d) : ℂ :=
  (((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) * Complex.I)

theorem sigma_conj (i : Fin d) (k : Mode d) : conj (sigma d i k) = -sigma d i k := by
  simp [sigma,Complex.conj_I]

/-- The test derivative multiplier follows from the already registered
physical integration-by-parts theorem on the full torus. -/
theorem scalarCoeff_dx (f : Torus d → ℝ) (hf : test (Phys d) f)
    (i : Fin d) (k : Mode d) :
    scalarCoeff d (dx (Phys d) f i) k = sigma d i k * scalarCoeff d f k := by
  have hLift : ContDiff ℝ ∞ (fun z : Fin d → ℝ =>
      f (fun j => (z j : UnitAddCircle))) := by
    simpa [Function.comp_def,O3TestGeometry.quotientPoint] using
      (lift_smooth d f hf).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.contDiff
  have H := ModifiedNSE.DimensionInitial.coefficient_coordinateDerivative f hLift i k
  unfold scalarCoeff sigma
  simp_rw [scalar_dx_eq d f i]
  exact H

end Tests

section Pairing
variable (d : ℕ)

private def coordinateMap (j : Fin d) : Vec d →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj j)

private def coordinateLp (v : E d) (j : Fin d) : Lp ℂ 2 (Phys d).μ :=
  (coordinateMap d j).compLp v

private theorem coordinateLp_ae (v : E d) (j : Fin d) :
    (fun x => coordinateLp d v j x) =ᵐ[(Phys d).μ] fun x => (v x j : ℂ) :=
  (coordinateMap d j).coeFn_compLp v

private theorem coordinateLp_coeff (v : E d) (j : Fin d) (k : Mode d) :
    UnitAddTorus.mFourierCoeff (coordinateLp d v j) k =
      (torusFourier d v k) j := by
  let L : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ :=
    PiLp.proj 2 (fun _ : Fin d => ℂ) j
  change _ = L (∫ x, UnitAddTorus.mFourier (-k) x • complexify d (v x)
    ∂(Phys d).μ)
  rw [← L.integral_comp_comm (O2PeriodicKineticCalibration.fourier_integrable d v k)]
  unfold UnitAddTorus.mFourierCoeff
  change (∫ x, UnitAddTorus.mFourier (-k) x • coordinateLp d v j x ∂(Phys d).μ) = _
  apply integral_congr_ae
  filter_upwards [coordinateLp_ae d v j] with x hx
  rw [hx,map_smul]
  rfl

private def testLp (f : Torus d → ℝ) (hf : Continuous f) :
    Lp ℂ 2 (Phys d).μ :=
  (⟨fun x => (f x : ℂ),Complex.continuous_ofReal.comp hf⟩ :
    C(Torus d,ℂ)).toLp 2 (Phys d).μ ℂ

private theorem testLp_ae (f : Torus d → ℝ) (hf : Continuous f) :
    (fun x => testLp d f hf x) =ᵐ[(Phys d).μ] fun x => (f x : ℂ) :=
  ContinuousMap.coeFn_toLp (Phys d).μ _

private theorem testLp_coeff (f : Torus d → ℝ) (hf : Continuous f) (k : Mode d) :
    UnitAddTorus.mFourierCoeff (testLp d f hf) k = scalarCoeff d f k := by
  unfold UnitAddTorus.mFourierCoeff scalarCoeff
  change (∫ x, UnitAddTorus.mFourier (-k) x • testLp d f hf x ∂(Phys d).μ) =
    ∫ x, UnitAddTorus.mFourier (-k) x • (f x : ℂ) ∂(Phys d).μ
  apply integral_congr_ae
  filter_upwards [testLp_ae d f hf] with x hx
  rw [hx]

/-- Full cross-Parseval pairing of a physical L² coordinate and a
continuous scalar test. Unlike an individual modal pairing, the
HasSum statement retains convergence of the whole signed series. -/
theorem scalar_pairing (v : E d) (j : Fin d) (f : Torus d → ℝ)
    (hf : Continuous f) :
    HasSum (fun k : Mode d => conj ((torusFourier d v k) j) * scalarCoeff d f k)
      ((∫ x, v x j * f x ∂(Phys d).μ : ℝ) : ℂ) := by
  have H := UnitAddTorus.hasSum_prod_mFourierCoeff
    (coordinateLp d v j) (testLp d f hf)
  have he : (∫ x, conj (coordinateLp d v j x) * testLp d f hf x ∂(Phys d).μ) =
      ((∫ x, v x j * f x ∂(Phys d).μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [coordinateLp_ae d v j,testLp_ae d f hf] with x h₁ h₂
    rw [h₁,h₂]
    simp
  change HasSum _ (∫ x, conj (coordinateLp d v j x) *
    testLp d f hf x ∂(Phys d).μ) at H
  rw [he] at H
  exact H.congr_fun (fun k => by rw [coordinateLp_coeff,testLp_coeff])

private theorem component_memLp (v : E d) (j : Fin d) :
    MemLp (fun x => v x j) 2 (Phys d).μ :=
  (Lp.memLp v).continuousLinearMap_comp (EuclideanSpace.proj j : Vec d →L[ℝ] ℝ)

private theorem test_memLp (f : Torus d → ℝ) (hf : Continuous f) :
    MemLp f 2 (Phys d).μ := by
  let F : C(Torus d,ℝ) := ⟨f,hf⟩
  exact (Lp.memLp (F.toLp 2 (Phys d).μ ℝ)).congr
    (ContinuousMap.coeFn_toLp (Phys d).μ F)

private theorem pairing_integrable (v : E d) (j : Fin d) (f : Torus d → ℝ)
    (hf : Continuous f) : Integrable (fun x => v x j * f x) (Phys d).μ :=
  (component_memLp d v j).integrable_mul (test_memLp d f hf)

/-- One directional scalar integration by parts. The conjugate of the
purely imaginary Fourier symbol supplies exactly the minus sign. -/
theorem scalar_weak_derivative (v w : E d) (i j : Fin d)
    (h : ∀ k : Mode d, torusFourier d w k = sigma d i k • torusFourier d v k)
    (f : Torus d → ℝ) (hf : test (Phys d) f) :
    (∫ x, w x j * f x ∂(Phys d).μ) =
      -(∫ x, v x j * dx (Phys d) f i x ∂(Phys d).μ) := by
  have P := scalar_pairing d w j f (test_continuous d f hf)
  have R := scalar_pairing d v j (dx (Phys d) f i) (dx_continuous d f hf i)
  have S := R.neg
  have S' : HasSum
      (fun k : Mode d => conj ((torusFourier d w k) j) * scalarCoeff d f k)
      (-((∫ x, v x j * dx (Phys d) f i x ∂(Phys d).μ : ℝ) : ℂ)) := by
    apply S.congr_fun
    intro k
    rw [h k,PiLp.smul_apply,smul_eq_mul,map_mul,sigma_conj,scalarCoeff_dx d f hf i]
    ring
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_neg] using P.unique S')

/-- O2's native Fourier gradient readout is sufficient for the full
physical distributional gradient, not merely necessary. -/
theorem weakGradient_of_modes (v : E d) (w : Fin d → E d)
    (h : ∀ i k, torusFourier d (w i) k = sigma d i k • torusFourier d v k) :
    weakGradient (Phys d) (fun x => v x) (fun i x => w i x) := by
  intro i f hf
  have hL (j : Fin d) : Integrable (fun x => w i x j * f x j) (Phys d).μ :=
    pairing_integrable d (w i) j _ (test_continuous d _ (component_test d f hf j))
  have hR (j : Fin d) : Integrable (fun x => v x j * (dx (Phys d) f i x) j) (Phys d).μ :=
    pairing_integrable d v j _
      ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).comp (dx_continuous d f hf i))
  have P (j : Fin d) := scalar_weak_derivative d v (w i) i j (h i)
    (fun x => f x j) (component_test d f hf j)
  simp_rw [component_dx d f hf i] at P
  have inner_mul (a b : Vec d) : ⟪a,b⟫_ℝ = ∑ j : Fin d, a j * b j := by
    simp [PiLp.inner_apply,RCLike.inner_apply,mul_comm]
  simp_rw [inner_mul]
  rw [integral_finsetSum _ (fun j _ => hL j),integral_finsetSum _ (fun j _ => hR j),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun j _ => P j)

/-- Transversality at every frequency implies the native distributional
divergence test, even when the kinetic trace is not in H¹. -/
theorem weakDiv_of_transverse (v : E d)
    (transverse : ∀ k : Mode d, ∑ i : Fin d, (k i:ℂ) * (torusFourier d v k) i = 0) :
    weakDiv (Phys d) (fun x => v x) := by
  intro f hf
  have P (i : Fin d) := scalar_pairing d v i (dx (Phys d) f i)
    (dx_continuous d f hf i)
  classical
  have H (F : Finset (Fin d)) :
      HasSum (fun k : Mode d => ∑ i ∈ F,
        conj ((torusFourier d v k) i) * scalarCoeff d (dx (Phys d) f i) k)
        (∑ i ∈ F, ((∫ x, v x i * dx (Phys d) f i x ∂(Phys d).μ : ℝ) : ℂ)) := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert i F hi ih =>
      simp only [Finset.sum_insert hi]
      exact (P i).add ih
  have hz (k : Mode d) :
      (∑ i : Fin d, conj ((torusFourier d v k) i) *
        scalarCoeff d (dx (Phys d) f i) k)=0 := by
    have hc : (∑ i : Fin d, (k i:ℂ) * conj ((torusFourier d v k) i))=0 := by
      simpa only [map_sum,map_mul,map_intCast,map_zero] using
        congrArg (starRingEnd ℂ) (transverse k)
    simp_rw [scalarCoeff_dx d f hf]
    calc
      _ = (((2*Real.pi:ℝ):ℂ)*Complex.I) *
            (∑ i : Fin d, (k i:ℂ)*conj ((torusFourier d v k) i)) *
              scalarCoeff d f k := by
        rw [Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        unfold sigma
        push_cast <;> ring
      _ = 0 := by rw [hc,mul_zero,zero_mul]
  have HS := H Finset.univ
  simp_rw [hz] at HS
  have hsum : (∑ i : Fin d,
      ((∫ x, v x i * dx (Phys d) f i x ∂(Phys d).μ : ℝ) : ℂ))=0 :=
    HS.unique (by simp : HasSum (fun _ : Mode d => (0:ℂ)) 0)
  rw [integral_finsetSum _ (fun i _ =>
    pairing_integrable d v i _ (dx_continuous d f hf i))]
  exact_mod_cast hsum

end Pairing

section Graph
variable (q : ℕ)
local notation "G" => FourierTrace.periodic (q+2) true

/-- The derivative classes constructed from the graph are the actual
weak spatial gradient, with the original physical dissipation. -/
theorem matched_weak_gradient (x : StokesSpectrum.H G) (v : E (q+2))
    (h : Matches q ((q:ℝ)/2) (StokesSpectrum.J G x) v) :
    ∃ w : Fin (q+2) → E (q+2),
      weakGradient (Phys (q+2)) (fun y => v y) (fun i y => w i y) ∧
      (∑ i, ‖w i‖^2) = ‖CriticalMetric.Q (CriticalMetric.kinetic G) q x‖^2 := by
  obtain ⟨w,hw,hn⟩ := gradient_classes q x v h
  exact ⟨w,weakGradient_of_modes (q+2) v w hw,hn⟩

/-- The nonzero-lattice graph constraint supplies physical weak
divergence at every observation time, independently of gradient
integrability. -/
theorem matching_weakDiv (r : ℝ) (x : StokesSpectrum.H G) (v : E (q+2))
    (h : Matches q r x v) :
    weakDiv (Phys (q+2)) (fun y => v y) := by
  apply weakDiv_of_transverse (q+2)
  intro k
  by_cases hk : k=0
  · subst k
    simp
  · have eq (i : Fin (q+2)) :
        (torusFourier (q+2) v k) i =
          O4PeriodicPhysicalData.raw q r x k i := by
      rw [O4PeriodicPhysicalData.raw_nonzero q r x k hk i]
      exact congrArg (fun z : FourierTrace.Velocity (q+2) => z i)
        (h.2 ⟨k,hk⟩)
    simp_rw [eq]
    exact O4PeriodicPhysicalData.raw_transverse q r x k

/-- Mean-zero is already implied by the literal zero-mode calibration.
This identifies the mean in the original weak witness, not a spectral
surrogate. -/
theorem matching_mean_zero (r : ℝ) (x : StokesSpectrum.H G) (v : E (q+2))
    (h : Matches q r x v) :
    (∫ y, v y ∂(Phys (q+2)).μ) = 0 := by
  have hz := h.1
  unfold torusFourier at hz
  simp only [neg_zero,UnitAddTorus.mFourier_zero,ContinuousMap.one_apply,one_smul] at hz
  rw [(complexify (q+2)).integral_comp_comm
    ((Lp.memLp v).integrable (by norm_num))] at hz
  apply norm_eq_zero.mp
  rw [← O2PeriodicKineticCalibration.complexify_norm (q+2),hz,norm_zero]

end Graph

#check @scalarCoeff_dx
#check @scalar_weak_derivative
#check @weakGradient_of_modes
#check @matched_weak_gradient
#check @weakDiv_of_transverse
#check @matching_weakDiv
#check @matching_mean_zero

end
end AttackOnStokes.Bridges.O6PeriodicWeakSpatial
