import FRONTIER_PRIME.Euler.LatticePoisson

/-! The Gaussian coefficient for a pair of mutually dual real coordinate maps.
The multiplier q is the change of volume under the first map. -/

namespace FrontierPrime.Expanded
open MeasureTheory UnitAddTorus
open scoped RealInnerProductSpace
set_option autoImplicit false

private theorem torus_phase {d : Type} [Fintype d] (m : d → ℤ) (x : d → ℝ) :
    mFourier (-m) (torusPoint x) =
      Complex.exp (((-2 * Real.pi * (∑ i, x i * (m i : ℝ)) : ℝ) : ℂ) * Complex.I) := by
  change (∏ i : d, fourier (-(m i)) (x i : UnitAddCircle)) = _
  simp only [fourier_coe_apply, Int.cast_neg, Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum]
  apply congrArg Complex.exp
  rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

private theorem gaussian_integral {d : Type} [Fintype d] (w : EuclideanSpace ℝ d) :
    (∫ v : EuclideanSpace ℝ d,
      Complex.exp (((-2 * Real.pi * ⟪v, w⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) =
      Complex.exp (-(Real.pi : ℂ) * (‖w‖ : ℂ) ^ 2) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ha : -(Real.pi : ℂ) ^ 2 * (‖w‖ : ℂ) ^ 2 / (Real.pi : ℂ) =
      -(Real.pi : ℂ) * (‖w‖ : ℂ) ^ 2 := by
    rw [div_eq_iff hπ]
    ring
  have h := fourier_gaussian_innerProductSpace
    (show 0 < (Real.pi : ℂ).re from Real.pi_pos) w
  rw [Real.fourier_eq', div_self hπ, Complex.one_cpow, one_mul] at h
  simpa only [smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, ha] using h

theorem gaussian_coeff {d : Type} [Fintype d]
    (A B : (d → ℝ) ≃L[ℝ] EuclideanSpace ℝ d) {q : ℝ} (hq : 0 < q)
    (hj : Measure.map A volume = ENNReal.ofReal q • (volume : Measure (EuclideanSpace ℝ d)))
    (hd : ∀ x y, ⟪A x, B y⟫_ℝ = ∑ i, x i * y i) (m : d → ℤ) :
    latticeCoeff (fun x => Complex.exp (-(Real.pi : ℂ) * (‖A x‖ : ℂ) ^ 2)) m =
      (q : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖B (fun i => (m i : ℝ))‖ : ℂ) ^ 2) := by
  let w := B (fun i => (m i : ℝ))
  let G := fun v : EuclideanSpace ℝ d =>
    Complex.exp (((-2 * Real.pi * ⟪v, w⟫_ℝ : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)
  have hm : MeasurableEmbedding (A : (d → ℝ) → EuclideanSpace ℝ d) :=
    A.toHomeomorph.measurableEmbedding
  calc
    _ = ∫ x, G (A x) := by
      unfold latticeCoeff
      apply integral_congr_ae
      filter_upwards with x
      dsimp only [G, w]
      rw [torus_phase, hd]
    _ = ∫ v, G v ∂Measure.map A volume := (hm.integral_map G).symm
    _ = _ := by
      rw [hj, integral_smul_measure, ENNReal.toReal_ofReal hq.le, Complex.real_smul]
      exact congrArg (fun z : ℂ => (q : ℂ) * z) (gaussian_integral w)

end FrontierPrime.Expanded
