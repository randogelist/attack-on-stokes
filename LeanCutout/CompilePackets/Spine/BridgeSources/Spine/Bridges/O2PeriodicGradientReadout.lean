import Spine.Bridges.O2PeriodicKineticCalibration
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# O2: native weak-gradient Fourier readout on the torus

The tests are the real and imaginary parts of the very Fourier characters
used by WeakQFDimensional.torusFourier, multiplied by a real coordinate
vector. Their translations are smooth and their spatial support is compact
because the physical domain is a compact torus.

No physical gradient-to-Fourier comparison is supplied as a premise of the
low-dimensional receiving theorem. The gradient is the actual L²
representative of the native Witness.grad, at the same good time and on
the same physical path.

Source candidate only; the native compiler has not checked this file.
The d>=5 signed nonlinear work estimate is not asserted here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace AttackOnStokes.Bridges.O2PeriodicGradientReadout

open MeasureTheory Set Filter AddCircle
open scoped ENNReal BigOperators InnerProductSpace ContDiff Topology
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
open O2PeriodicSignedWork O2PeriodicKineticCalibration

noncomputable section

abbrev Torus (d : ℕ) := UnitAddTorus (Fin d)

def angular (d : ℕ) (k : Lattice d) (i : Fin d) : ℝ :=
  2 * Real.pi * (k i : ℝ)

/-- Negative character, in exactly the native Fourier convention. -/
def character (d : ℕ) (k : Lattice d) (x : Torus d) : ℂ :=
  UnitAddTorus.mFourier (-k) x

private def exponentCoeff (d : ℕ) (k : Lattice d) (i : Fin d) : ℂ :=
  -(angular d k i : ℂ) * Complex.I

private theorem fourier_input_add (n : ℤ)
    (x y : AddCircle (1 : ℝ)) :
    fourier n (x+y) = fourier n x * fourier n y := by
  simp only [fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul]

/-- The full translation law supplies smoothness in the Euclidean chart
without differentiating a quotient map. -/
theorem character_translate (d : ℕ) (k : Lattice d)
    (x : Torus d) (z : Vec d) :
    character d k ((periodic d).translate x z) =
      character d k x *
        ∏ j : Fin d, Complex.exp ((z j : ℂ) * exponentCoeff d k j) := by
  classical
  unfold character
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change fourier ((-k) i) (x i + (z i : AddCircle (1 : ℝ))) =
    fourier ((-k) i) (x i) *
      Complex.exp ((z i : ℂ) * exponentCoeff d k i)
  rw [fourier_input_add]
  have h : fourier ((-k) i) (z i : AddCircle (1 : ℝ)) =
      Complex.exp ((z i : ℂ) * exponentCoeff d k i) := by
    rw [fourier_coe_apply]
    congr 1
    simp [exponentCoeff, angular] <;> push_cast <;> ring
  rw [h]

theorem character_smooth (d : ℕ) (k : Lattice d) (x : Torus d) :
    ContDiff ℝ ∞ (fun z : Vec d => character d k ((periodic d).translate x z)) := by
  simp_rw [character_translate]
  fun_prop

theorem character_line (d : ℕ) (k : Lattice d)
    (i : Fin d) (x : Torus d) (t : ℝ) :
    character d k ((periodic d).translate x (t • EuclideanSpace.single i 1)) =
      character d k x * Complex.exp ((t : ℂ) * exponentCoeff d k i) := by
  classical
  rw [character_translate]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp [PiLp.smul_apply, PiLp.single_apply]
  · intro j _ hj
    simp [PiLp.smul_apply, PiLp.single_apply, hj]
  · simp

theorem character_line_deriv (d : ℕ) (k : Lattice d)
    (i : Fin d) (x : Torus d) :
    HasDerivAt
      (fun t : ℝ => character d k ((periodic d).translate x
        (t • EuclideanSpace.single i 1)))
      (exponentCoeff d k i * character d k x) 0 := by
  let c := exponentCoeff d k i
  have H := ((Complex.hasDerivAt_exp ((0 : ℂ)*c)).comp (0 : ℂ)
    ((hasDerivAt_id (0 : ℂ)).mul_const c)).comp_ofReal
  simp_rw [character_line]
  simpa [c, mul_comm, mul_left_comm, mul_assoc] using
    H.const_mul (character d k x)

private theorem exponent_re (d : ℕ) (k : Lattice d)
    (i : Fin d) (z : ℂ) :
    (exponentCoeff d k i * z).re = angular d k i * z.im := by
  simp [exponentCoeff, Complex.mul_re, Complex.mul_im]

private theorem exponent_im (d : ℕ) (k : Lattice d)
    (i : Fin d) (z : ℂ) :
    (exponentCoeff d k i * z).im = -(angular d k i * z.re) := by
  simp [exponentCoeff, Complex.mul_re, Complex.mul_im]

private def pickRe (d : ℕ) (j : Fin d) : ℂ →L[ℝ] Vec d :=
  Complex.reCLM.smulRight (EuclideanSpace.single j 1)

private def pickIm (d : ℕ) (j : Fin d) : ℂ →L[ℝ] Vec d :=
  Complex.imCLM.smulRight (EuclideanSpace.single j 1)

def realTest (d : ℕ) (k : Lattice d) (j : Fin d) (x : Torus d) : Vec d :=
  pickRe d j (character d k x)

def imagTest (d : ℕ) (k : Lattice d) (j : Fin d) (x : Torus d) : Vec d :=
  pickIm d j (character d k x)

theorem realTest_valid (d : ℕ) (k : Lattice d) (j : Fin d) :
    test (periodic d) (realTest d k j) := by
  refine ⟨HasCompactSupport.of_compactSpace _, ?_⟩
  intro x
  exact (pickRe d j).contDiff.comp (character_smooth d k x)

theorem imagTest_valid (d : ℕ) (k : Lattice d) (j : Fin d) :
    test (periodic d) (imagTest d k j) := by
  refine ⟨HasCompactSupport.of_compactSpace _, ?_⟩
  intro x
  exact (pickIm d j).contDiff.comp (character_smooth d k x)

theorem realTest_dx (d : ℕ) (k : Lattice d) (i j : Fin d) (x : Torus d) :
    dx (periodic d) (realTest d k j) i x =
      (angular d k i * (character d k x).im) • EuclideanSpace.single j 1 := by
  have H := (pickRe d j).hasFDerivAt.comp_hasDerivAt
    (character_line_deriv d k i x)
  change deriv (fun s : ℝ => pickRe d j (character d k
      ((periodic d).translate x (s • EuclideanSpace.single i 1)))) 0 = _
  rw [show deriv (fun s : ℝ => pickRe d j (character d k
      ((periodic d).translate x (s • EuclideanSpace.single i 1)))) 0 =
      pickRe d j (exponentCoeff d k i * character d k x) from H.deriv]
  change ((exponentCoeff d k i * character d k x).re) •
    EuclideanSpace.single j 1 = _
  rw [exponent_re]

theorem imagTest_dx (d : ℕ) (k : Lattice d) (i j : Fin d) (x : Torus d) :
    dx (periodic d) (imagTest d k j) i x =
      -(angular d k i * (character d k x).re) • EuclideanSpace.single j 1 := by
  have H := (pickIm d j).hasFDerivAt.comp_hasDerivAt
    (character_line_deriv d k i x)
  change deriv (fun s : ℝ => pickIm d j (character d k
      ((periodic d).translate x (s • EuclideanSpace.single i 1)))) 0 = _
  rw [show deriv (fun s : ℝ => pickIm d j (character d k
      ((periodic d).translate x (s • EuclideanSpace.single i 1)))) 0 =
      pickIm d j (exponentCoeff d k i * character d k x) from H.deriv]
  change ((exponentCoeff d k i * character d k x).im) •
    EuclideanSpace.single j 1 = _
  rw [exponent_im]

private theorem inner_coordinate (d : ℕ) (v : Vec d)
    (j : Fin d) (r : ℝ) :
    ⟪v, r • EuclideanSpace.single j 1⟫_ℝ = r * v j := by
  simp [inner_smul_right, EuclideanSpace.inner_single_right]

/-- Real readout of the actual vector Bochner integral. -/
theorem coefficient_re (d : ℕ) (a : Field (periodic d))
    (k : Lattice d) (j : Fin d) :
    ((torusFourier d a k) j).re =
      ∫ x, (character d k x).re * a x j ∂(periodic d).μ := by
  let L : EuclideanSpace ℂ (Fin d) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((PiLp.proj 2 (fun _ : Fin d => ℂ) j).restrictScalars ℝ)
  change L (∫ x, UnitAddTorus.mFourier (-k) x • complexify d (a x)
    ∂(periodic d).μ) = _
  rw [← L.integral_comp_comm (fourier_integrable d a k)]
  apply integral_congr_ae
  exact .of_forall fun x => by
    change ((UnitAddTorus.mFourier (-k) x • complexify d (a x)) j).re = _
    simp only [PiLp.smul_apply, complexify_coordinate, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, character]

theorem coefficient_im (d : ℕ) (a : Field (periodic d))
    (k : Lattice d) (j : Fin d) :
    ((torusFourier d a k) j).im =
      ∫ x, (character d k x).im * a x j ∂(periodic d).μ := by
  let L : EuclideanSpace ℂ (Fin d) →L[ℝ] ℝ :=
    Complex.imCLM.comp ((PiLp.proj 2 (fun _ : Fin d => ℂ) j).restrictScalars ℝ)
  change L (∫ x, UnitAddTorus.mFourier (-k) x • complexify d (a x)
    ∂(periodic d).μ) = _
  rw [← L.integral_comp_comm (fourier_integrable d a k)]
  apply integral_congr_ae
  exact .of_forall fun x => by
    change ((UnitAddTorus.mFourier (-k) x • complexify d (a x)) j).im = _
    simp only [PiLp.smul_apply, complexify_coordinate, smul_eq_mul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_add, character]

/-- Moving a native weak-gradient identity to L² representatives changes
neither side of any spatial test. -/
theorem weakGradient_congr (d : ℕ) (a : Field (periodic d))
    (g : Fin d → Field (periodic d)) (u : Torus d → Vec d)
    (h : Fin d → Torus d → Vec d)
    (au : (fun x => a x) =ᵐ[(periodic d).μ] u)
    (gh : ∀ i, (fun x => g i x) =ᵐ[(periodic d).μ] h i)
    (weak : weakGradient (periodic d) u h) :
    weakGradient (periodic d) (fun x => a x) (fun i x => g i x) := by
  intro i φ hφ
  calc
    _ = ∫ x, ⟪h i x, φ x⟫_ℝ ∂(periodic d).μ := by
      apply integral_congr_ae
      filter_upwards [gh i] with x hx
      rw [hx]
    _ = -(∫ x, ⟪u x, dx (periodic d) φ i x⟫_ℝ ∂(periodic d).μ) :=
      weak i φ hφ
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [au] with x hx
      rw [hx]

/-- The two real native gradient tests give exactly the complex Fourier
identity. The sign follows from the negative Fourier character. -/
theorem gradient_readout_of_weak (d : ℕ) (a : Field (periodic d))
    (g : Fin d → Field (periodic d))
    (weak : weakGradient (periodic d) (fun x => a x) (fun i x => g i x)) :
    GradientReadout d a g := by
  intro i k
  have R (j : Fin d) :
      ((torusFourier d (g i) k) j).re =
        -(angular d k i * ((torusFourier d a k) j).im) := by
    have H := weak i (realTest d k j) (realTest_valid d k j)
    change (∫ x, ⟪g i x, realTest d k j x⟫_ℝ ∂(periodic d).μ) =
      -(∫ x, ⟪a x, dx (periodic d) (realTest d k j) i x⟫_ℝ
        ∂(periodic d).μ) at H
    simp_rw [realTest_dx] at H
    simp only [realTest, pickRe, ContinuousLinearMap.smulRight_apply,
      Complex.reCLM_apply, inner_coordinate] at H
    -- Re-express the derivative integral with a constant multiplier.
    have H' : (∫ x, (character d k x).re * g i x j ∂(periodic d).μ) =
        -(∫ x, angular d k i * ((character d k x).im * a x j)
          ∂(periodic d).μ) := calc
      _ = -(∫ x, (angular d k i * (character d k x).im) * a x j
          ∂(periodic d).μ) := H
      _ = _ := by
        congr 1
        apply integral_congr_ae
        exact .of_forall fun _ => by ring
    rw [integral_const_mul, ← coefficient_im] at H'
    simpa only [coefficient_re] using H'
  have I (j : Fin d) :
      ((torusFourier d (g i) k) j).im =
        angular d k i * ((torusFourier d a k) j).re := by
    have H := weak i (imagTest d k j) (imagTest_valid d k j)
    change (∫ x, ⟪g i x, imagTest d k j x⟫_ℝ ∂(periodic d).μ) =
      -(∫ x, ⟪a x, dx (periodic d) (imagTest d k j) i x⟫_ℝ
        ∂(periodic d).μ) at H
    simp_rw [imagTest_dx] at H
    simp only [imagTest, pickIm, ContinuousLinearMap.smulRight_apply,
      Complex.imCLM_apply, inner_coordinate] at H
    have H' : (∫ x, (character d k x).im * g i x j ∂(periodic d).μ) =
        -(∫ x, (-angular d k i) * ((character d k x).re * a x j)
          ∂(periodic d).μ) := calc
      _ = -(∫ x, -(angular d k i * (character d k x).re) * a x j
          ∂(periodic d).μ) := H
      _ = _ := by
        congr 1
        apply integral_congr_ae
        exact .of_forall fun _ => by ring
    rw [integral_const_mul, ← coefficient_re] at H'
    simpa only [coefficient_im, neg_mul, neg_neg] using H'
  ext j
  · rw [R j]
    simp [PiLp.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, angular]
  · rw [I j]
    simp [PiLp.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, angular]

/-- No replacement path or external derivative witness is used. -/
theorem native_gradient_readout (d : ℕ) (ν : ℝ) :
    NativeGradientReadout d ν := by
  classical
  intro a p
  filter_upwards [p.2.gradient, ae_restrict_mem measurableSet_Ici] with t ht ht0
  let g : Fin d → Field (periodic d) :=
    fun i => (ht.1 i).toLp (p.2.grad t i)
  have same (i : Fin d) :
      (fun x => g i x) =ᵐ[(periodic d).μ] p.2.grad t i :=
    (ht.1 i).coeFn_toLp
  exact ⟨g, same, gradient_readout_of_weak d (p.1 t) g
    (weakGradient_congr d (p.1 t) g (p.2.raw t) (p.2.grad t)
      (p.2.represents t ht0) same ht.2)⟩

/-- Complete source-level low-dimensional O2 route; no analytical
gradient readout premise remains. Weak existence is a separate MMSM input. -/
theorem O2_PERIODIC_ADMISSION_LE_FOUR
    (d : ℕ) (hd : 2 ≤ d) (hd4 : d ≤ 4)
    (D ν : ℝ) (hD : 0 < D) (hν : 0 < ν) :
    HilbertAdmission (periodic d) (torusSq d (d-2)) D ν :=
  O2_PERIODIC_ADMISSION_LE_FOUR_OF_GRADIENT_READOUT d hd hd4 D ν hD hν
    (native_gradient_readout d ν)

#check @gradient_readout_of_weak
#check @native_gradient_readout
#check @O2_PERIODIC_ADMISSION_LE_FOUR

end
end AttackOnStokes.Bridges.O2PeriodicGradientReadout
