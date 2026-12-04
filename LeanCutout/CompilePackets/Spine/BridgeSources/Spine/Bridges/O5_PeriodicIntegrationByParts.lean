import Spine.Bridges.O5_PeriodicCharacterTests
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Constructions
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # O5 periodic integration by parts in native Haar measure

All smoothness statements refer to the original native test predicate.
A lift through the quotient is smooth, and its coordinate derivative
descends to the native dx. The open quotient gives continuity of both
the test and dx on the compact torus.

To integrate a derivative, use the FTC on each coordinate circle over
one complete period, then Haar invariance and Fubini. Thus no separate
differentiation-under-the-integral theorem or boundary trace is needed.

This proves the candidate scalar Fourier derivative identity for
arbitrary native smooth tests, not only individual characters.
The weak-gradient pairing and final native compilation remain separate.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter LineDeriv
open scoped ENNReal Topology InnerProductSpace BigOperators ContDiff Interval
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

abbrev NativeTorus (d : ℕ) := UnitAddTorus (Fin d)

private def periodicQ (d : ℕ) (y : Vec d) : NativeTorus d :=
  fun i => (y i : AddCircle (1:ℝ))

private theorem periodicQ_quotient (d : ℕ) :
    IsQuotientMap (periodicQ d) := by
  let q : (Fin d → ℝ) → NativeTorus d :=
    fun r i => (r i : AddCircle (1:ℝ))
  have ho : IsOpenMap q :=
    IsOpenMap.piMap
      (fun _ => QuotientAddGroup.isOpenMap_coe
        (N:=AddSubgroup.zmultiples (1:ℝ)))
      (Eventually.of_forall fun _ x => Quotient.exists_rep x)
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have he : periodicQ d = q ∘ L := rfl
  have hc : Continuous q :=
    continuous_pi fun i =>
      (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)
  rw [he]
  apply (ho.comp L.toHomeomorph.isOpenMap).isQuotientMap
    (hc.comp L.continuous)
  intro x
  obtain ⟨r,hr⟩ := periodic_point_lift d x
  refine ⟨L.symm r,?_⟩
  change q (L (L.symm r)) = x
  rw [L.apply_symm_apply]
  exact funext hr

private theorem nativeTranslate_zero (d : ℕ) (x : NativeTorus d) :
    (periodic d).translate x 0 = x := by
  funext i
  simp [periodic]

private theorem nativeTranslate_origin (d : ℕ) (y : Vec d) :
    (periodic d).translate 0 y = periodicQ d y := by
  funext i
  simp [periodic,periodicQ]

private theorem nativeTranslate_add (d : ℕ) (x : NativeTorus d) (y z : Vec d) :
    (periodic d).translate ((periodic d).translate x y) z =
      (periodic d).translate x (y+z) := by
  funext i
  change (x i + (y i : AddCircle (1:ℝ))) + (z i : AddCircle (1:ℝ)) =
    x i + ((y i + z i : ℝ) : AddCircle (1:ℝ))
  rw [AddCircle.coe_add,add_assoc]

private theorem nativeTranslate_eq_add (d : ℕ) (x : NativeTorus d) (y : Vec d) :
    (periodic d).translate x y = periodicQ d y + x := by
  funext i
  exact add_comm _ _

private theorem nativeTranslate_continuous (d : ℕ) :
    Continuous (fun z : NativeTorus d × Vec d => (periodic d).translate z.1 z.2) := by
  simp_rw [nativeTranslate_eq_add]
  exact ((periodicQ_quotient d).continuous.comp continuous_snd).add continuous_fst

private def periodicDirection (d : ℕ) (j : Fin d) : Vec d :=
  EuclideanSpace.single j 1

section SmoothTests

variable (d : ℕ) {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every native smooth test is continuous in the actual quotient
topology. It is not necessary to impose a new test topology. -/
theorem periodicNativeTest_continuous (φ : NativeTorus d → E)
    (hφ : test (periodic d) φ) : Continuous φ := by
  apply (periodicQ_quotient d).continuous_iff.mpr
  simpa only [Function.comp_def,nativeTranslate_origin] using (hφ.2 0).continuous

/-- Identify dx at a translated point with the directional derivative
of the smooth Euclidean lift through the original point. -/
theorem periodicNativeDx_lift (φ : NativeTorus d → E)
    (hφ : test (periodic d) φ) (j : Fin d) (x : NativeTorus d) (y : Vec d) :
    dx (periodic d) φ j ((periodic d).translate x y) =
      fderiv ℝ (fun z : Vec d => φ ((periodic d).translate x z)) y
        (periodicDirection d j) := by
  let f (z : Vec d) := φ ((periodic d).translate x z)
  have he : dx (periodic d) φ j ((periodic d).translate x y) =
      lineDeriv ℝ f y (periodicDirection d j) := by
    unfold dx lineDeriv f periodicDirection
    simp_rw [nativeTranslate_add]
  rw [he]
  exact ((hφ.2 x).differentiable (by simp) y).lineDeriv_eq_fderiv

theorem periodicNativeDx_continuous (φ : NativeTorus d → E)
    (hφ : test (periodic d) φ) (j : Fin d) :
    Continuous (dx (periodic d) φ j) := by
  apply (periodicQ_quotient d).continuous_iff.mpr
  have H := ((hφ.2 0).continuous_fderiv (by simp)).clm_apply
    (continuous_const : Continuous (fun _ : Vec d => periodicDirection d j))
  convert H using 1
  funext y
  rw [Function.comp_apply,← nativeTranslate_origin,
    periodicNativeDx_lift d φ hφ]

/-- The actual derivative along a coordinate circle, at every real
parameter, not just at the initial point of the native definition. -/
theorem periodicNativeLine_hasDerivAt (φ : NativeTorus d → E)
    (hφ : test (periodic d) φ) (j : Fin d) (x : NativeTorus d) (s : ℝ) :
    HasDerivAt (fun t : ℝ => φ ((periodic d).translate x
      (t • periodicDirection d j)))
      (dx (periodic d) φ j ((periodic d).translate x
        (s • periodicDirection d j))) s := by
  let f (y : Vec d) := φ ((periodic d).translate x y)
  let e := periodicDirection d j
  have hf := ((hφ.2 x).differentiable (by simp) (s • e)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => t • e) e s := by
    simpa only [one_smul] using (hasDerivAt_id s).smul_const e
  have H := hf.comp_hasDerivAt s hline
  rw [periodicNativeDx_lift d φ hφ j x (s • e)]
  exact H

theorem periodicNativeTest_postcomp (φ : NativeTorus d → E)
    (hφ : test (periodic d) φ) (L : E →L[ℝ] F) :
    test (periodic d) (fun x => L (φ x)) :=
  ⟨isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _),
    fun x => L.contDiff.comp (hφ.2 x)⟩

theorem periodicNativeDx_postcomp (φ : NativeTorus d → E)
    (hφ : test (periodic d) φ) (L : E →L[ℝ] F) (j : Fin d)
    (x : NativeTorus d) :
    dx (periodic d) (fun y => L (φ y)) j x =
      L (dx (periodic d) φ j x) := by
  have h := periodicNativeLine_hasDerivAt d φ hφ j x 0
  simp only [zero_smul,nativeTranslate_zero] at h
  have H := L.hasFDerivAt.comp_hasDerivAt 0 h
  exact H.deriv

private theorem periodicDirection_period (j : Fin d) (x : NativeTorus d) :
    (periodic d).translate x (periodicDirection d j) = x := by
  funext i
  by_cases hi : i = j
  · subst i
    simp [periodic,periodicDirection,EuclideanSpace.single_apply,AddCircle.coe_period]
  · simp [periodic,periodicDirection,EuclideanSpace.single_apply,hi]

end SmoothTests

local instance periodicHaarIBP (d : ℕ) : Measure.IsAddHaarMeasure (periodic d).μ := by
  change Measure.IsAddHaarMeasure (Measure.pi (fun _ : Fin d =>
    (AddCircle.haarAddCircle : Measure (AddCircle (1:ℝ)))))
  infer_instance

local instance periodicProbabilityIBP (d : ℕ) : IsProbabilityMeasure (periodic d).μ := by
  change IsProbabilityMeasure (Measure.pi (fun _ : Fin d =>
    (AddCircle.haarAddCircle : Measure (AddCircle (1:ℝ)))))
  infer_instance

/-- The integral of an actual native derivative vanishes. Fubini is
applied to a jointly continuous function on a compact window times
the torus, so the integral interchange has genuine integrability. -/
theorem periodicNativeDx_integral_zero (d : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (φ : NativeTorus d → E) (hφ : test (periodic d) φ) (j : Fin d) :
    (∫ x, dx (periodic d) φ j x ∂(periodic d).μ) = 0 := by
  let μ := (periodic d).μ
  let F (s : ℝ) (x : NativeTorus d) :=
    dx (periodic d) φ j ((periodic d).translate x (s • periodicDirection d j))
  have hF : Continuous (Function.uncurry F) :=
    (periodicNativeDx_continuous d φ hφ j).comp
      ((nativeTranslate_continuous d).comp
        (continuous_snd.prodMk (continuous_fst.smul continuous_const)))
  have hi : IntegrableOn (Function.uncurry F)
      (Icc (0:ℝ) 1 ×ˢ (univ : Set (NativeTorus d))) (volume.prod μ) :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  have hi' : Integrable (Function.uncurry F)
      ((volume.restrict (uIoc (0:ℝ) 1)).prod μ) := by
    have H := hi.mono_set (Set.prod_mono Ioc_subset_Icc_self (Subset.rfl))
    simpa only [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ,
      uIoc_of_le zero_le_one] using H
  have hline (x : NativeTorus d) : (∫ s in (0:ℝ)..1,F s x) = 0 := by
    have hc : Continuous (fun s : ℝ => F s x) :=
      hF.comp (continuous_id.prodMk continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => periodicNativeLine_hasDerivAt d φ hφ j x s) hc.intervalIntegrable]
    simp only [one_smul,zero_smul,periodicDirection_period,nativeTranslate_zero,sub_self]
  have hHaar (s : ℝ) :
      (∫ x,F s x ∂μ) = ∫ x,dx (periodic d) φ j x ∂μ := by
    simp only [F,nativeTranslate_eq_add]
    exact integral_add_left_eq_self _ _
  calc
    _ = ∫ s in (0:ℝ)..1, (∫ x,dx (periodic d) φ j x ∂μ) := by simp
    _ = ∫ s in (0:ℝ)..1,∫ x,F s x ∂μ := by simp_rw [hHaar]
    _ = ∫ x,(∫ s in (0:ℝ)..1,F s x) ∂μ :=
      intervalIntegral_integral_swap hi'
    _ = 0 := by simp_rw [hline,integral_zero]

theorem periodicNativeTest_mul (d : ℕ) (f g : NativeTorus d → ℂ)
    (hf : test (periodic d) f) (hg : test (periodic d) g) :
    test (periodic d) (fun x => f x * g x) :=
  ⟨isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _),
    fun x => (hf.2 x).mul (hg.2 x)⟩

theorem periodicNativeDx_mul (d : ℕ) (f g : NativeTorus d → ℂ)
    (hf : test (periodic d) f) (hg : test (periodic d) g)
    (j : Fin d) (x : NativeTorus d) :
    dx (periodic d) (fun y => f y * g y) j x =
      dx (periodic d) f j x * g x + f x * dx (periodic d) g j x := by
  have Hf := periodicNativeLine_hasDerivAt d f hf j x 0
  have Hg := periodicNativeLine_hasDerivAt d g hg j x 0
  have H := Hf.mul Hg
  simpa only [Pi.mul_apply,zero_smul,nativeTranslate_zero] using H.deriv

theorem periodicDerivativeSymbol_neg (d : ℕ) (j : Fin d) (k : TorusMode d) :
    derivativeSymbol d j (latticeVector d (-k)) =
      -derivativeSymbol d j (latticeVector d k) := by
  simp [derivativeSymbol,latticeVector]
  <;> ring

private theorem periodicContinuous_integrable (d : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : NativeTorus d → E) (hf : Continuous f) :
    Integrable f (periodic d).μ :=
  hf.integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _))

/-- Fourier derivative identity for every native smooth scalar test.
The sign comes from differentiating the negative Fourier character.
This is the arbitrary-test identity needed for the converse gradient. -/
theorem periodicNativeDx_fourier_integral (d : ℕ)
    (φ : NativeTorus d → ℂ) (hφ : test (periodic d) φ)
    (j : Fin d) (k : TorusMode d) :
    (∫ x,UnitAddTorus.mFourier (-k) x * dx (periodic d) φ j x ∂(periodic d).μ) =
      derivativeSymbol d j (latticeVector d k) *
        (∫ x,UnitAddTorus.mFourier (-k) x * φ x ∂(periodic d).μ) := by
  let χ : NativeTorus d → ℂ := UnitAddTorus.mFourier (-k)
  let c := derivativeSymbol d j (latticeVector d k)
  have hχ : test (periodic d) χ := periodicCharacter_native_test d (-k)
  have H := periodicNativeDx_integral_zero d (fun x => χ x * φ x)
    (periodicNativeTest_mul d χ φ hχ hφ) j
  have he : dx (periodic d) (fun x => χ x * φ x) j =
      fun x => -c*(χ x*φ x) + χ x*dx (periodic d) φ j x := by
    funext x
    rw [periodicNativeDx_mul d χ φ hχ hφ]
    change dx (periodic d) (UnitAddTorus.mFourier (-k)) j x * φ x +
      χ x*dx (periodic d) φ j x = _
    rw [periodicCharacter_dx,periodicDerivativeSymbol_neg]
    ring
  have hc := periodicNativeTest_continuous d φ hφ
  have hD := periodicNativeDx_continuous d φ hφ j
  have hχc := periodicNativeTest_continuous d χ hχ
  rw [he,integral_add
    (periodicContinuous_integrable d _ (continuous_const.mul (hχc.mul hc)))
    (periodicContinuous_integrable d _ (hχc.mul hD)),
    integral_const_mul,neg_mul] at H
  exact eq_of_sub_eq_zero (by
    calc
      (∫ x,χ x * dx (periodic d) φ j x ∂(periodic d).μ) -
          c * (∫ x,χ x * φ x ∂(periodic d).μ) =
        -(c * (∫ x,χ x * φ x ∂(periodic d).μ)) +
          (∫ x,χ x * dx (periodic d) φ j x ∂(periodic d).μ) := by abel
      _ = 0 := H)

#check @periodicNativeTest_continuous
#check @periodicNativeDx_continuous
#check @periodicNativeLine_hasDerivAt
#check @periodicNativeDx_integral_zero
#check @periodicNativeDx_fourier_integral

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
