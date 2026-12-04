import Spine.Bridges.O3PeriodicH1Tests
import Spine.Bridges.O3TestGeometry
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# O3.4: physical weak transport by H¹ test approximation

For a literal L² transporting field with native weak divergence zero,
the product of one H¹ component and one smooth component is an
admissible extended divergence test. Prove this by simultaneous
finite Fourier approximation of the component and its actual weak
gradient. Multiplication by the smooth component and its derivatives
is bounded on the compact torus.

No weak velocity is treated as a smooth test. Every spatial integral
below has integrability evidence. Uncompiled source candidate.
-/
namespace AttackOnStokes.Bridges.O3PeriodicTransportSkew

open MeasureTheory Set Filter Function
open scoped ENNReal InnerProductSpace ContDiff Topology BigOperators
open D3_QFB.EnergyPath O2PeriodicGradientReadout O2PeriodicKineticCalibration
open O3PeriodicH1Tests

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private abbrev M (d : ℕ) := periodic d

private theorem origin (d : ℕ) (x : Torus d) : (M d).translate x 0=x :=
  O3TestGeometry.origin (M d) (O3TestGeometry.periodicCover d) x

private theorem chart_smooth (d : ℕ) {b : Torus d → ℝ} (hb : test (M d) b) :
    ContDiff ℝ ∞ (fun x : Vec d => b ((O3TestGeometry.periodicCover d).q x)) := by
  let C := O3TestGeometry.periodicCover d
  simpa only [C.translate_eq,zero_add] using hb.2 (C.q 0)

private theorem test_continuous (d : ℕ) {b : Torus d → ℝ} (hb : test (M d) b) :
    Continuous b :=
  (O3TestGeometry.periodicCover d).openQuotient.isQuotientMap.continuous_iff.mpr
    (chart_smooth d hb).continuous

private theorem line_diff {d : ℕ} {b : Torus d → ℝ} (hb : test (M d) b)
    (i : Fin d) (x : Torus d) :
    DifferentiableAt ℝ (fun r : ℝ => b ((M d).translate x
      (r • EuclideanSpace.single i 1))) 0 :=
  ((hb.2 x).comp (contDiff_id.smul contDiff_const)).differentiable (by simp) _

/-- Continuity of the actual spatial derivative descends through the
same open quotient as the original test. -/
theorem derivative_continuous (d : ℕ) {b : Torus d → ℝ}
    (hb : test (M d) b) (i : Fin d) :
    Continuous (dx (M d) b i) := by
  let C := O3TestGeometry.periodicCover d
  let f := fun x : Vec d => b (C.q x)
  have hc : ContDiff ℝ ∞ f := chart_smooth d hb
  have read (x : Vec d) :
      dx (M d) b i (C.q x) = fderiv ℝ f x (EuclideanSpace.single i 1) := by
    let e : Vec d := EuclideanSpace.single i 1
    have H : HasDerivAt (fun r : ℝ => x+r • e) e 0 := by
      simpa only [zero_add] using (hasDerivAt_const (0:ℝ) x).add
        ((hasDerivAt_id (0:ℝ)).smul_const e)
    have h := (hc.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq H (by simp)
    simpa only [dx,C.translate_eq,Function.comp_def,f,e] using h.deriv
  apply C.openQuotient.isQuotientMap.continuous_iff.mpr
  have h := (hc.continuous_fderiv (by simp)).clm_apply
    (continuous_const : Continuous (fun _ : Vec d => EuclideanSpace.single i (1:ℝ)))
  convert h using 1
  funext x
  exact read x

private theorem product_test (d : ℕ) {b c : Torus d → ℝ}
    (hb : test (M d) b) (hc : test (M d) c) :
    test (M d) (fun x => b x*c x) :=
  ⟨HasCompactSupport.of_compactSpace _,fun x => (hb.2 x).mul (hc.2 x)⟩

private theorem product_dx {d : ℕ} {b c : Torus d → ℝ}
    (hb : test (M d) b) (hc : test (M d) c) (i : Fin d) (x : Torus d) :
    dx (M d) (fun x => b x*c x) i x =
      dx (M d) b i x*c x+b x*dx (M d) c i x := by
  unfold dx
  rw [deriv_mul (line_diff hb i x) (line_diff hc i x),zero_smul,origin]

private def pair (d : ℕ) : RL2 d →L[ℝ] RL2 d →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing volume 2 2

private def weight (d : ℕ) (a : Field (M d)) (i : Fin d)
    (b : C(Torus d,ℝ)) : RL2 d :=
  (ContinuousLinearMap.mul ℝ ℝ).holder 2 (realCoordinate d a i)
    (b.toLp ∞ volume ℝ)

private theorem weight_ae (d : ℕ) (a : Field (M d)) (i : Fin d)
    (b : C(Torus d,ℝ)) :
    (fun x => weight d a i b x) =ᵐ[volume] fun x => a x i*b x := by
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder
    (r:=2) (realCoordinate d a i) (b.toLp ∞ volume ℝ),
    realCoordinate_ae d a i,ContinuousMap.coeFn_toLp volume b] with x hx hy hz
  change weight d a i b x = _
  rw [weight,hx,hy,hz]
  rfl

private theorem paired {d : ℕ} (a : Field (M d)) (i : Fin d)
    (b : C(Torus d,ℝ)) (f : RL2 d) (z : Torus d → ℝ)
    (hz : (fun x => f x) =ᵐ[volume] z) :
    Integrable (fun x => a x i*b x*z x) volume ∧
      pair d (weight d a i b) f = ∫ x, a x i*b x*z x := by
  have he : (fun x => weight d a i b x*f x) =ᵐ[volume]
      (fun x => a x i*b x*z x) := (weight_ae d a i b).mul hz
  refine ⟨((Lp.memLp (weight d a i b)).integrable_mul (Lp.memLp f)).congr he,?_⟩
  rw [pair,ContinuousLinearMap.lpPairing_eq_integral]
  exact integral_congr_ae he

private theorem sum_limit {A J : Type*} {l : Filter A}
    (s : Finset J) (f : J → A → ℝ) (b : J → ℝ)
    (h : ∀ i, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun n => ∑ i ∈ s,f i n) l (𝓝 (∑ i ∈ s,b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (tendsto_const_nhds : Tendsto (fun _ : A => (0:ℝ)) l (𝓝 0))
  | insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using (h i).add ih

/-- The product rule inside weak divergence testing for one genuine
H¹ component. The transporting field itself needs only L² and
native weak divergence zero. No spatial smoothness of w is assumed. -/
theorem scalar_transport_skew (d : ℕ) (a w : Field (M d))
    (g : Fin d → Field (M d)) (read : GradientReadout d w g)
    (divfree : weakDiv (M d) (fun x => a x))
    (j : Fin d) (b : Torus d → ℝ) (hb : test (M d) b) :
    Integrable (fun x => ∑ i : Fin d,
      (a x i*b x*g i x j+a x i*dx (M d) b i x*w x j)) volume ∧
    (∫ x, ∑ i : Fin d,
      (a x i*b x*g i x j+a x i*dx (M d) b i x*w x j)) = 0 := by
  let B : C(Torus d,ℝ) := ⟨b,test_continuous d hb⟩
  let D (i : Fin d) : C(Torus d,ℝ) :=
    ⟨dx (M d) b i,derivative_continuous d hb i⟩
  let term (i : Fin d) (S : Finset (Mode d)) :=
    pair d (weight d a i B) (partial d (g i) j S)+
      pair d (weight d a i (D i)) (partial d w j S)
  let lim (i : Fin d) :=
    pair d (weight d a i B) (realCoordinate d (g i) j)+
      pair d (weight d a i (D i)) (realCoordinate d w j)
  have conv (i : Fin d) : Tendsto (term i) atTop (𝓝 (lim i)) :=
    (((pair d (weight d a i B)).continuous.tendsto _).comp
      (partial_tendsto d (g i) j)).add
      (((pair d (weight d a i (D i))).continuous.tendsto _).comp
        (partial_tendsto d w j))
  have hl := sum_limit Finset.univ term lim conv
  have finite_zero (S : Finset (Mode d)) : (∑ i : Fin d,term i S)=0 := by
    let p := polynomial d w j S
    have hp : test (M d) p := polynomial_test d w j S
    have dp (i : Fin d) :
        (fun x => partial d (g i) j S x) =ᵐ[volume] dx (M d) p i := by
      filter_upwards [partial_ae d (g i) j S] with x hx
      rw [hx,show dx (M d) p i x=polynomial d (g i) j S x from
        polynomial_dx d w g read i j S x]
    have H1 (i : Fin d) :=
      paired a i B (partial d (g i) j S) (dx (M d) p i) (dp i)
    have H2 (i : Fin d) :=
      paired a i (D i) (partial d w j S) p (partial_ae d w j S)
    calc
      _ = ∑ i : Fin d, ∫ x,
          a x i*b x*dx (M d) p i x + a x i*dx (M d) b i x*p x := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [term]
        rw [(H1 i).2,(H2 i).2,integral_add (H1 i).1 (H2 i).1]
      _ = ∫ x, ∑ i : Fin d,
          (a x i*b x*dx (M d) p i x + a x i*dx (M d) b i x*p x) :=
        (integral_finsetSum Finset.univ (fun i _ => (H1 i).1.add (H2 i).1)).symm
      _ = ∫ x, ∑ i : Fin d, a x i*dx (M d) (fun y => p y*b y) i x := by
        apply integral_congr_ae
        exact .of_forall fun x => Finset.sum_congr rfl fun i _ => by
          rw [product_dx hp hb]; ring
      _ = 0 := divfree _ (product_test d hp hb)
  have hz : Tendsto (fun S : Finset (Mode d) => ∑ i : Fin d,term i S)
      atTop (𝓝 (0:ℝ)) := by
    apply tendsto_const_nhds.congr'
    exact .of_forall fun S => (finite_zero S).symm
  have zero := tendsto_nhds_unique hl hz
  have H1 (i : Fin d) := paired a i B (realCoordinate d (g i) j)
    (fun x => g i x j) (realCoordinate_ae d (g i) j)
  have H2 (i : Fin d) := paired a i (D i) (realCoordinate d w j)
    (fun x => w x j) (realCoordinate_ae d w j)
  refine ⟨integrable_finsetSum Finset.univ (fun i _ => (H1 i).1.add (H2 i).1),?_⟩
  calc
    _ = ∑ i : Fin d, ∫ x,
        (a x i*b x*g i x j+a x i*dx (M d) b i x*w x j) :=
      integral_finsetSum Finset.univ (fun i _ => (H1 i).1.add (H2 i).1)
    _ = ∑ i : Fin d,lim i := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [lim]
      rw [integral_add (H1 i).1 (H2 i).1,(H1 i).2,(H2 i).2]
    _ = 0 := zero

/-- Smooth vector reference component tests. -/
private theorem component_test (d : ℕ) {b : Torus d → Vec d}
    (hb : test (M d) b) (j : Fin d) : test (M d) (fun x => b x j) :=
  ⟨HasCompactSupport.of_compactSpace _,fun x =>
    (PiLp.proj 2 (fun _ : Fin d => ℝ) j).contDiff.comp (hb.2 x)⟩

private theorem component_dx (d : ℕ) {b : Torus d → Vec d}
    (hb : test (M d) b) (i j : Fin d) (x : Torus d) :
    dx (M d) (fun y => b y j) i x = dx (M d) b i x j := by
  let f := fun r : ℝ => b ((M d).translate x (r • EuclideanSpace.single i 1))
  have h : DifferentiableAt ℝ f 0 :=
    ((hb.2 x).comp (contDiff_id.smul contDiff_const)).differentiable (by simp) _
  exact ((PiLp.proj 2 (fun _ : Fin d => ℝ) j).hasFDerivAt.comp_hasDerivAt
    h.hasDerivAt).deriv

/-- Exact vector transport skewness at one genuine weak H¹ slice,
against a smooth physical reference. This is the nonlinear
integration-by-parts identity needed for the signed cross rate. -/
theorem vector_transport_skew (d : ℕ) (a w : Field (M d))
    (g : Fin d → Field (M d)) (read : GradientReadout d w g)
    (divfree : weakDiv (M d) (fun x => a x))
    (b : Torus d → Vec d) (hb : test (M d) b) :
    Integrable (fun x => ∑ i : Fin d,
      a x i*(⟪g i x,b x⟫_ℝ+⟪w x,dx (M d) b i x⟫_ℝ)) volume ∧
    (∫ x, ∑ i : Fin d,
      a x i*(⟪g i x,b x⟫_ℝ+⟪w x,dx (M d) b i x⟫_ℝ))=0 := by
  have H (j : Fin d) := scalar_transport_skew d a w g read divfree j
    (fun x => b x j) (component_test d hb j)
  let f (j : Fin d) (x : Torus d) :=
    ∑ i : Fin d,(a x i*b x j*g i x j+a x i*
      dx (M d) (fun y => b y j) i x*w x j)
  have eq (x : Torus d) :
      (∑ i : Fin d,a x i*(⟪g i x,b x⟫_ℝ+⟪w x,dx (M d) b i x⟫_ℝ)) =
        ∑ j : Fin d,f j x := by
    unfold f
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [PiLp.inner_apply,Real.inner_apply,Finset.mul_sum,
      ← Finset.sum_add_distrib,component_dx d hb]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hi : Integrable (fun x => ∑ j : Fin d,f j x) volume :=
    integrable_finsetSum Finset.univ (fun j _ => (H j).1)
  refine ⟨hi.congr (.of_forall fun x => (eq x).symm),?_⟩
  calc
    _ = ∫ x, ∑ j : Fin d,f j x := integral_congr_ae (.of_forall eq)
    _ = ∑ j : Fin d,∫ x,f j x :=
      integral_finsetSum Finset.univ (fun j _ => (H j).1)
    _ = 0 := by simp only [show ∀ j : Fin d, (∫ x,f j x)=0 from fun j => (H j).2,
      Finset.sum_const_zero]

#check @scalar_transport_skew
#check @vector_transport_skew
end
end AttackOnStokes.Bridges.O3PeriodicTransportSkew
