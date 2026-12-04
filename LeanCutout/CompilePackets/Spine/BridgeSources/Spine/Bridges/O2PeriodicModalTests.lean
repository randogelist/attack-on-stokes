import Spine.Bridges.O2PeriodicGradientReadout
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# O2: transverse physical Fourier modes and admissible momentum tests

Derive the Fourier transversality of the original weak velocity from
its native weak divergence. Construct the actual compact spacetime
momentum tests from a smooth compact time multiplier and a transverse
real amplitude. In particular no pressure coefficient or artificial
strong trajectory is introduced.

The subsequent temporal primitive must still be calibrated from these
tests. This source is uncompiled and is not an O2 closure receipt.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace AttackOnStokes.Bridges.O2PeriodicModalTests

open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators InnerProductSpace ContDiff Topology
open D3_QFB.EnergyPath WeakQFDimensional O2PeriodicSignedWork
open O2PeriodicKineticCalibration O2PeriodicGradientReadout

noncomputable section

def realChar (d : ℕ) (k : Lattice d) (x : Torus d) : ℝ :=
  (character d k x).re

def imagChar (d : ℕ) (k : Lattice d) (x : Torus d) : ℝ :=
  (character d k x).im

theorem realChar_valid (d : ℕ) (k : Lattice d) :
    test (periodic d) (realChar d k) := by
  refine ⟨HasCompactSupport.of_compactSpace _, ?_⟩
  intro x
  exact Complex.reCLM.contDiff.comp (character_smooth d k x)

theorem imagChar_valid (d : ℕ) (k : Lattice d) :
    test (periodic d) (imagChar d k) := by
  refine ⟨HasCompactSupport.of_compactSpace _, ?_⟩
  intro x
  exact Complex.imCLM.contDiff.comp (character_smooth d k x)

theorem realChar_derivative (d : ℕ) (k : Lattice d) (i : Fin d) (x : Torus d) :
    HasDerivAt (fun t : ℝ => realChar d k ((periodic d).translate x
      (t • EuclideanSpace.single i 1))) (angular d k i * imagChar d k x) 0 := by
  have H := character_line_deriv d k i x
  change HasDerivAt _ ((-(angular d k i : ℂ) * Complex.I) * character d k x) 0 at H
  have R := Complex.reCLM.hasFDerivAt.comp_hasDerivAt H
  change HasDerivAt (fun t : ℝ => realChar d k ((periodic d).translate x
    (t • EuclideanSpace.single i 1))) ((-(angular d k i : ℂ) * Complex.I) *
      character d k x).re 0 at R
  apply R.congr_deriv
  simp [imagChar, Complex.mul_re, Complex.mul_im]

theorem imagChar_derivative (d : ℕ) (k : Lattice d) (i : Fin d) (x : Torus d) :
    HasDerivAt (fun t : ℝ => imagChar d k ((periodic d).translate x
      (t • EuclideanSpace.single i 1))) (angular d k i * (-realChar d k x)) 0 := by
  have H := character_line_deriv d k i x
  change HasDerivAt _ ((-(angular d k i : ℂ) * Complex.I) * character d k x) 0 at H
  have R := Complex.imCLM.hasFDerivAt.comp_hasDerivAt H
  change HasDerivAt (fun t : ℝ => imagChar d k ((periodic d).translate x
    (t • EuclideanSpace.single i 1))) ((-(angular d k i : ℂ) * Complex.I) *
      character d k x).im 0 at R
  apply R.congr_deriv
  simp [realChar, Complex.mul_re, Complex.mul_im] <;> ring

theorem realChar_dx (d : ℕ) (k : Lattice d) (i : Fin d) (x : Torus d) :
    dx (periodic d) (realChar d k) i x = angular d k i * imagChar d k x :=
  (realChar_derivative d k i x).deriv

theorem imagChar_dx (d : ℕ) (k : Lattice d) (i : Fin d) (x : Torus d) :
    dx (periodic d) (imagChar d k) i x = angular d k i * (-realChar d k x) :=
  (imagChar_derivative d k i x).deriv

/-- Coordinate integrability follows by applying continuous linear
readouts to the existing native Fourier Bochner integrand. -/
theorem realChar_coordinate_integrable (d : ℕ) (a : Field (periodic d))
    (k : Lattice d) (i : Fin d) :
    Integrable (fun x => realChar d k x * a x i) (periodic d).μ := by
  let L : EuclideanSpace ℂ (Fin d) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((PiLp.proj 2 (fun _ : Fin d => ℂ) i).restrictScalars ℝ)
  have hi := L.integrable_comp (fourier_integrable d a k)
  apply hi.congr
  exact .of_forall fun x => by
    change ((UnitAddTorus.mFourier (-k) x • complexify d (a x)) i).re = _
    simp [PiLp.smul_apply, complexify_coordinate, smul_eq_mul,
      Complex.mul_re, realChar, character]

theorem imagChar_coordinate_integrable (d : ℕ) (a : Field (periodic d))
    (k : Lattice d) (i : Fin d) :
    Integrable (fun x => imagChar d k x * a x i) (periodic d).μ := by
  let L : EuclideanSpace ℂ (Fin d) →L[ℝ] ℝ :=
    Complex.imCLM.comp ((PiLp.proj 2 (fun _ : Fin d => ℂ) i).restrictScalars ℝ)
  have hi := L.integrable_comp (fourier_integrable d a k)
  apply hi.congr
  exact .of_forall fun x => by
    change ((UnitAddTorus.mFourier (-k) x • complexify d (a x)) i).im = _
    simp [PiLp.smul_apply, complexify_coordinate, smul_eq_mul,
      Complex.mul_im, imagChar, character]

/-- The actual weak divergence enforces the complex transverse relation
at every frequency. No strong Sobolev trace is needed. -/
theorem transverse_of_weakDiv (d : ℕ) (a : Field (periodic d))
    (divfree : weakDiv (periodic d) (fun x => a x)) (k : Lattice d) :
    (∑ i : Fin d, (angular d k i : ℂ) * (torusFourier d a k) i) = 0 := by
  classical
  have R := divfree (imagChar d k) (imagChar_valid d k)
  have I := divfree (realChar d k) (realChar_valid d k)
  simp_rw [imagChar_dx] at R
  simp_rw [realChar_dx] at I
  have rint (i : Fin d) :
      Integrable (fun x => a x i * (angular d k i * (-realChar d k x)))
        (periodic d).μ := by
    apply ((realChar_coordinate_integrable d a k i).const_mul
      (-angular d k i)).congr
    exact .of_forall fun x => by ring
  have iint (i : Fin d) :
      Integrable (fun x => a x i * (angular d k i * imagChar d k x))
        (periodic d).μ := by
    apply ((imagChar_coordinate_integrable d a k i).const_mul
      (angular d k i)).congr
    exact .of_forall fun x => by ring
  rw [integral_finsetSum Finset.univ (fun i _ => rint i)] at R
  rw [integral_finsetSum Finset.univ (fun i _ => iint i)] at I
  have re0 : (∑ i : Fin d, angular d k i * ((torusFourier d a k) i).re) = 0 := by
    have H (i : Fin d) :
        (∫ x, a x i * (angular d k i * (-realChar d k x)) ∂(periodic d).μ) =
          -(angular d k i * ((torusFourier d a k) i).re) := by
      rw [coefficient_re, ← integral_const_mul, ← integral_neg]
      apply integral_congr
      intro x
      unfold realChar
      ring
    simp_rw [H, Finset.sum_neg_distrib, neg_eq_zero] at R
    exact R
  have im0 : (∑ i : Fin d, angular d k i * ((torusFourier d a k) i).im) = 0 := by
    have H (i : Fin d) :
        (∫ x, a x i * (angular d k i * imagChar d k x) ∂(periodic d).μ) =
          angular d k i * ((torusFourier d a k) i).im := by
      rw [coefficient_im, ← integral_const_mul]
      apply integral_congr
      intro x
      unfold imagChar
      ring
    simp_rw [H] at I
    exact I
  apply Complex.ext
  · change Complex.reCLM (∑ i : Fin d,
      (angular d k i : ℂ) * (torusFourier d a k) i) = Complex.reCLM 0
    rw [map_sum, map_zero]
    simpa [Complex.mul_re] using re0
  · change Complex.imCLM (∑ i : Fin d,
      (angular d k i : ℂ) * (torusFourier d a k) i) = Complex.imCLM 0
    rw [map_sum, map_zero]
    simpa [Complex.mul_im] using im0

theorem path_transverse {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) {t : ℝ} (ht : 0 ≤ t) (k : Lattice d) :
    (∑ i : Fin d, (angular d k i : ℂ) * (torusFourier d (p.1 t) k) i) = 0 := by
  apply transverse_of_weakDiv
  intro φ hφ
  rw [← p.2.divFree t ht φ hφ]
  apply integral_congr_ae
  filter_upwards [p.2.represents t ht] with x hx
  simp [hx]

/-- The complex angular wave vector and its exact Leray projection. -/
def modeWave (d : ℕ) (k : Lattice d) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun i => (angular d k i : ℂ))

def modeProject (d : ℕ) (k : Lattice d) :
    EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
  (ℂ ∙ modeWave d k)ᗮ.starProjection

theorem wave_inner (d : ℕ) (k : Lattice d) (z : EuclideanSpace ℂ (Fin d)) :
    ⟪modeWave d k,z⟫_ℂ = ∑ i : Fin d, (angular d k i : ℂ) * z i := by
  simp [PiLp.inner_apply, modeWave, RCLike.inner_apply, mul_comm]

/-- Pressure removal in the native modal work pairing. -/
theorem projection_pairing {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) {t : ℝ} (ht : 0 ≤ t) (k : Lattice d)
    (f : EuclideanSpace ℂ (Fin d)) :
    ⟪modeProject d k f,torusFourier d (p.1 t) k⟫_ℂ =
      ⟪f,torusFourier d (p.1 t) k⟫_ℂ := by
  have H : ⟪modeWave d k,torusFourier d (p.1 t) k⟫_ℂ = 0 := by
    rw [wave_inner]
    exact path_transverse p ht k
  have K := ((ℂ ∙ modeWave d k)ᗮ).starProjection_inner_eq_zero f
    (torusFourier d (p.1 t) k) (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr H)
  rw [inner_sub_left, sub_eq_zero] at K
  exact K.symm

/-- General separated compact momentum test. The scalar spatial
derivatives have one shared angular factor, so transversality of the
amplitude makes the divergence vanish exactly. -/
theorem separated_momentum_test (d : ℕ) (k : Lattice d)
    (b : Vec d) (hb : (∑ i : Fin d, angular d k i * b i) = 0)
    (φ ψ : Torus d → ℝ) (hφ : test (periodic d) φ)
    (der : ∀ i x, HasDerivAt (fun r : ℝ => φ ((periodic d).translate x
      (r • EuclideanSpace.single i 1))) (angular d k i * ψ x) 0)
    (η : ℝ → ℝ) (smooth : ContDiff ℝ ∞ η) (compact : HasCompactSupport η) :
    weakTest (periodic d) (fun t x => η t • (φ x • b)) := by
  classical
  refine ⟨?_,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact
      (compact.prod (isCompact_univ : IsCompact (univ : Set (Torus d))))
    intro z hz
    refine ⟨?_, mem_univ _⟩
    by_contra hn
    exact hz (by simp [Function.uncurry, image_eq_zero_of_notMem_tsupport hn])
  · intro x
    exact (smooth.comp contDiff_fst).smul (((hφ.2 x).comp contDiff_snd).smul_const b)
  · intro t x
    have D (i : Fin d) : dx (periodic d) (fun y => η t • (φ y • b)) i x =
        (η t * (angular d k i * ψ x)) • b := by
      have h := ((der i x).smul_const b).const_smul (η t)
      simpa only [dx, smul_smul] using h.deriv
    simp_rw [D, PiLp.smul_apply, smul_eq_mul]
    calc
      _ = (η t * ψ x) * (∑ i : Fin d, angular d k i * b i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [hb,mul_zero]

theorem real_momentum_test (d : ℕ) (k : Lattice d) (b : Vec d)
    (hb : (∑ i : Fin d, angular d k i * b i) = 0)
    (η : ℝ → ℝ) (smooth : ContDiff ℝ ∞ η) (compact : HasCompactSupport η) :
    weakTest (periodic d) (fun t x => η t • (realChar d k x • b)) :=
  separated_momentum_test d k b hb (realChar d k) (imagChar d k)
    (realChar_valid d k) (realChar_derivative d k) η smooth compact

theorem imag_momentum_test (d : ℕ) (k : Lattice d) (b : Vec d)
    (hb : (∑ i : Fin d, angular d k i * b i) = 0)
    (η : ℝ → ℝ) (smooth : ContDiff ℝ ∞ η) (compact : HasCompactSupport η) :
    weakTest (periodic d) (fun t x => η t • (imagChar d k x • b)) :=
  separated_momentum_test d k b hb (imagChar d k) (fun x => -realChar d k x)
    (imagChar_valid d k) (imagChar_derivative d k) η smooth compact

#check @path_transverse
#check @projection_pairing
#check @real_momentum_test
#check @imag_momentum_test

end
end AttackOnStokes.Bridges.O2PeriodicModalTests
