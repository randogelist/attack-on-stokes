import FRONTIER_PRIME.Euler.ScalePair

/-! For frames of covolume one, integral pairings in both directions
suffice for exact Poisson reflection. Each direction is an inclusion. -/
namespace FrontierPrime.Expanded
open MeasureTheory
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable {d : Type} [Fintype d]

def dualCoefficients (A : LatticeFrame d) : EuclideanSpace ℝ d →ₗ[ℝ] (d → ℝ) where
  toFun v i := ⟪A (Pi.basisFun ℝ d i), v⟫
  map_add' u v := funext fun _ => inner_add_right _ _ _
  map_smul' r u := funext fun _ => real_inner_smul_right _ _ _

theorem dualCoefficients_dot (A : LatticeFrame d) (x : d → ℝ) (v : EuclideanSpace ℝ d) :
    ⟪A x, v⟫ = ∑ i, x i * dualCoefficients A v i := by
  have he : ∑ i : d, x i • Pi.basisFun ℝ d i = x := by
    simpa only [Pi.basisFun_repr] using (Pi.basisFun ℝ d).sum_repr x
  conv_lhs => rw [← he, map_sum, sum_inner]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, real_inner_smul_left] <;> rfl

theorem dualCoefficients_injective (A : LatticeFrame d) : Function.Injective (dualCoefficients A) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro v hv
  have he := dualCoefficients_dot A (A.symm v) v
  rw [A.apply_symm_apply, hv] at he
  exact by simpa using he

def dualCoordinates (A : LatticeFrame d) : EuclideanSpace ℝ d ≃L[ℝ] (d → ℝ) :=
  ((dualCoefficients A).linearEquivOfInjective (dualCoefficients_injective A)
    (by rw [finrank_euclideanSpace, Module.finrank_fintype_fun_eq_card])).toContinuousLinearEquiv

theorem dualCoordinates_pair (A : LatticeFrame d) (hA : MeasurePreserving A) :
    LatticePair A (dualCoordinates A).symm 1 := by
  constructor
  · rw [ENNReal.ofReal_one, one_smul]
    exact hA.map_eq
  · intro x y
    rw [dualCoefficients_dot]
    change ∑ i, x i * dualCoordinates A ((dualCoordinates A).symm y) i = _
    rw [ContinuousLinearEquiv.apply_symm_apply]

def IntegralImage (A M : LatticeFrame d) : Prop :=
  ∃ w : (d → ℤ) → EuclideanSpace ℝ d, Function.Injective w ∧
    (∀ z, ‖w z‖ = ‖M (fun i => (z i : ℝ))‖) ∧
    ∀ z i, ∃ n : ℤ, ⟪A (Pi.basisFun ℝ d i), w z⟫ = (n : ℝ)

theorem IntegralImage.subseries {A M : LatticeFrame d} (h : IntegralImage A M) :
    ∃ p : (d → ℤ) → (d → ℤ), Function.Injective p ∧
      ∀ z, ‖(dualCoordinates A).symm (fun i => (p z i : ℝ))‖ =
        ‖M (fun i => (z i : ℝ))‖ := by
  obtain ⟨w,hw,hn,hi⟩ := h
  choose p hp using hi
  have he (z : d → ℤ) : dualCoordinates A (w z) = fun i => (p z i : ℝ) := funext (hp z)
  refine ⟨p, ?_, fun z => ?_⟩
  · intro z z' hz
    apply hw
    apply (dualCoordinates A).injective
    rw [he, he, hz]
  · rw [← he, ContinuousLinearEquiv.symm_apply_apply, hn]

private theorem theta_summable (A : LatticeFrame d) :
    Summable (fun z : d → ℤ => Real.exp (-Real.pi * ‖A (fun i => (z i : ℝ))‖^2)) := by
  apply Complex.summable_ofReal.mp
  simpa only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_exp] using (gaussian_series A).1

theorem IntegralImage.lower [Nonempty d] {A M : LatticeFrame d} (h : IntegralImage A M)
    (hA : MeasurePreserving A) (t : ℝ) :
    Real.exp t * latticeTheta (scaleFrame M t) ≤ latticeTheta (scaleFrame A (-t)) := by
  obtain ⟨p,hp,he⟩ := h.subseries
  rw [gaussian_poisson _ _ (Real.exp_pos t) (scale_pair (dualCoordinates_pair A hA) t)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos t).le
  refine Summable.tsum_le_tsum_of_inj p hp (fun _ _ => (Real.exp_pos _).le) ?_
    (theta_summable (scaleFrame M t)) (theta_summable (scaleFrame (dualCoordinates A).symm t))
  intro z
  simp only [scaleFrame_apply, norm_smul, he, le_refl]

theorem integral_image_reflection [Nonempty d] {A M : LatticeFrame d}
    (hA : MeasurePreserving A) (hM : MeasurePreserving M)
    (h : IntegralImage A M) (h' : IntegralImage M A) (t : ℝ) :
    latticeTheta (scaleFrame A (-t)) = Real.exp t * latticeTheta (scaleFrame M t) := by
  apply le_antisymm _ (h.lower hA t)
  have he := mul_le_mul_of_nonneg_left (h'.lower hM (-t)) (Real.exp_pos t).le
  rwa [neg_neg, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at he

end
end FrontierPrime.Expanded
