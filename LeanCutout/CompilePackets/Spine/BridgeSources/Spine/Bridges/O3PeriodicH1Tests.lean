import Spine.Bridges.O3PeriodicVectorProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# O3.4: genuine H¹ scalar tests from the native periodic gradient

The error is not itself a smooth test. Its real scalar components
and first derivatives are approximated simultaneously by finite
Fourier polynomials, using the exact O2 gradient coefficient readout
and Mathlib's L² Fourier series. The same cutoff is used for the
velocity and each derivative; the zero mode is not discarded.

This is source preparation, not a native compilation receipt.
-/
namespace AttackOnStokes.Bridges.O3PeriodicH1Tests

open MeasureTheory Set Filter Function
open scoped ENNReal InnerProductSpace ContDiff Topology BigOperators
open D3_QFB.EnergyPath WeakQFDimensional
open O2PeriodicKineticCalibration O2PeriodicGradientReadout
open UnitAddTorus

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Mode (d : ℕ) := Fin d → ℤ
abbrev RL2 (d : ℕ) := Lp ℝ 2 (volume : Measure (Torus d))
abbrev CL2 (d : ℕ) := Lp ℂ 2 (volume : Measure (Torus d))

def realCoordinate (d : ℕ) (u : Field (periodic d)) (j : Fin d) : RL2 d :=
  (PiLp.proj 2 (fun _ : Fin d => ℝ) j).compLp u

theorem realCoordinate_ae (d : ℕ) (u : Field (periodic d)) (j : Fin d) :
    (fun x => realCoordinate d u j x) =ᵐ[volume] fun x => u x j :=
  (PiLp.proj 2 (fun _ : Fin d => ℝ) j).coeFn_compLp u

def coeff (d : ℕ) (u : Field (periodic d)) (j : Fin d) (k : Mode d) : ℂ :=
  (torusFourier d u k) j

def polynomial (d : ℕ) (u : Field (periodic d)) (j : Fin d)
    (S : Finset (Mode d)) (x : Torus d) : ℝ :=
  (∑ k ∈ S, coeff d u j k * mFourier k x).re

def complexPartial (d : ℕ) (u : Field (periodic d)) (j : Fin d)
    (S : Finset (Mode d)) : CL2 d :=
  ∑ k ∈ S, coeff d u j k • mFourierLp 2 k

def partial (d : ℕ) (u : Field (periodic d)) (j : Fin d)
    (S : Finset (Mode d)) : RL2 d :=
  Complex.reCLM.compLp (complexPartial d u j S)

theorem partial_ae (d : ℕ) (u : Field (periodic d)) (j : Fin d)
    (S : Finset (Mode d)) :
    (fun x => partial d u j S x) =ᵐ[volume] polynomial d u j S := by
  have H (k : Mode d) :
      (fun x => (coeff d u j k • mFourierLp 2 k) x) =ᵐ[volume]
        fun x => coeff d u j k*mFourier k x := by
    filter_upwards [Lp.coeFn_smul (coeff d u j k) (mFourierLp 2 k),
      coeFn_mFourierLp 2 k] with x hx hy
    simp [hx,hy,smul_eq_mul]
  have hall := ae_all_iff.mpr H
  filter_upwards [Complex.reCLM.coeFn_compLp (complexPartial d u j S),
    Lp.coeFn_fun_finsetSum S (fun k => coeff d u j k • mFourierLp 2 k),
    hall] with x hx hy hz
  change partial d u j S x = _
  rw [partial,hx]
  change ((complexPartial d u j S x).re) = _
  have E : complexPartial d u j S x = ∑ k ∈ S, coeff d u j k*mFourier k x := by
    change (∑ k ∈ S, coeff d u j k • mFourierLp 2 k) x = _
    rw [hy]
    exact Finset.sum_congr rfl fun k _ => hz k
  rw [E,polynomial]

private theorem coordinate_re (d : ℕ) (u : Field (periodic d)) (j : Fin d) :
    Complex.reCLM.compLp (O3PeriodicVectorProduct.coordinate d u j) =
      realCoordinate d u j := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLp (O3PeriodicVectorProduct.coordinate d u j),
    O3PeriodicVectorProduct.coordinate_ae d u j,realCoordinate_ae d u j]
    with x hx hy hz
  rw [hx,hy,hz]
  simp

/-- All finite subsets, directed by inclusion, converge in the
literal scalar L² space. This uses full Parseval, not just Bessel. -/
theorem partial_tendsto (d : ℕ) (u : Field (periodic d)) (j : Fin d) :
    Tendsto (partial d u j) atTop (𝓝 (realCoordinate d u j)) := by
  have H := hasSum_mFourier_series_L2 (O3PeriodicVectorProduct.coordinate d u j)
  have hc : Tendsto (complexPartial d u j) atTop
      (𝓝 (O3PeriodicVectorProduct.coordinate d u j)) := by
    simpa only [HasSum,complexPartial,coeff,
      O3PeriodicVectorProduct.coordinate_coeff] using H
  let L : CL2 d →L[ℝ] RL2 d := Complex.reCLM.compLpL 2 volume
  have hl := (L.continuous.tendsto _).comp hc
  change Tendsto (partial d u j) atTop
    (𝓝 (Complex.reCLM.compLp (O3PeriodicVectorProduct.coordinate d u j))) at hl
  simpa only [coordinate_re] using hl

private theorem positive_character_deriv (d : ℕ) (k : Mode d)
    (i : Fin d) (x : Torus d) :
    HasDerivAt (fun r : ℝ => mFourier k
      ((periodic d).translate x (r • EuclideanSpace.single i 1)))
      (((angular d k i : ℝ) : ℂ)*Complex.I*mFourier k x) 0 := by
  have H := character_line_deriv d (-k) i x
  change HasDerivAt (fun r : ℝ => mFourier (-(-k))
      ((periodic d).translate x (r • EuclideanSpace.single i 1)))
      (-(angular d (-k) i : ℂ)*Complex.I*mFourier (-(-k)) x) 0 at H
  simpa only [neg_neg,angular,Pi.neg_apply,Int.cast_neg,mul_neg,
    Complex.ofReal_neg] using H

/-- Every finite approximation is a smooth compact scalar spatial
test on the actual torus, not merely a formal frequency sum. -/
theorem polynomial_test (d : ℕ) (u : Field (periodic d)) (j : Fin d)
    (S : Finset (Mode d)) :
    test (periodic d) (polynomial d u j S) := by
  constructor
  · exact HasCompactSupport.of_compactSpace _
  · intro x
    unfold polynomial
    apply Complex.reCLM.contDiff.comp
    apply ContDiff.sum
    intro k _
    have H := character_smooth d (-k) x
    have H' : ContDiff ℝ ∞ (fun z : Vec d =>
        mFourier k ((periodic d).translate x z)) := by
      simpa only [character,neg_neg] using H
    exact contDiff_const.mul H'

/-- The derivative polynomial uses exactly the SAME cutoff applied
to the supplied weak gradient. The derivative is of the actual
real-valued spatial test. -/
theorem polynomial_dx (d : ℕ) (u : Field (periodic d))
    (g : Fin d → Field (periodic d)) (read : GradientReadout d u g)
    (i j : Fin d) (S : Finset (Mode d)) (x : Torus d) :
    dx (periodic d) (polynomial d u j S) i x =
      polynomial d (g i) j S x := by
  have H : HasDerivAt (fun r : ℝ =>
      ∑ k ∈ S, coeff d u j k * mFourier k
        ((periodic d).translate x (r • EuclideanSpace.single i 1)))
      (∑ k ∈ S, coeff d u j k *
        (((angular d k i : ℝ) : ℂ)*Complex.I*mFourier k x)) 0 := by
    apply HasDerivAt.fun_sum
    intro k _
    exact (positive_character_deriv d k i x).const_mul _
  have H' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt H
  unfold dx polynomial
  rw [show deriv (fun s : ℝ =>
        (∑ k ∈ S, coeff d u j k * mFourier k
          ((periodic d).translate x (s • EuclideanSpace.single i 1))).re) 0 =
      (∑ k ∈ S, coeff d u j k *
        (((angular d k i : ℝ) : ℂ)*Complex.I*mFourier k x)).re from H'.deriv]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  unfold coeff
  rw [read i k,PiLp.smul_apply,smul_eq_mul]
  simp only [angular]
  ring

/-- Simultaneous physical H¹ approximation of every component of
the original energy field, retaining its exact gradient readout. -/
theorem h1_component (d : ℕ) (u : Field (periodic d))
    (g : Fin d → Field (periodic d))
    (read : GradientReadout d u g) (j : Fin d) :
    (∀ S : Finset (Mode d), test (periodic d) (polynomial d u j S)) ∧
    (∀ S, (fun x => partial d u j S x) =ᵐ[volume] polynomial d u j S) ∧
    Tendsto (partial d u j) atTop (𝓝 (realCoordinate d u j)) ∧
    ∀ i : Fin d,
      (∀ S, (fun x => partial d (g i) j S x) =ᵐ[volume]
        dx (periodic d) (polynomial d u j S) i) ∧
      Tendsto (partial d (g i) j) atTop (𝓝 (realCoordinate d (g i) j)) := by
  refine ⟨polynomial_test d u j,partial_ae d u j,partial_tendsto d u j,?_⟩
  intro i
  refine ⟨?_,partial_tendsto d (g i) j⟩
  intro S
  filter_upwards [partial_ae d (g i) j S] with x hx
  rw [hx,polynomial_dx d u g read i j S x]

#check @h1_component
#check @polynomial_dx
#check @partial_tendsto
end
end AttackOnStokes.Bridges.O3PeriodicH1Tests
