import FRONTIER_PRIME.Euler.UnitReflection

/-! A coordinate enumeration of the nonzero class lattices gives an exact
formula for classTheta. The torsion order and the power of two both matter. -/
namespace FrontierPrime.Expanded.IdealOrbit
open MeasureTheory NumberField NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem
set_option autoImplicit false
noncomputable section

attribute [local instance] logAction logAction_measurable logAction_invariant
variable (K : Type) [Field K] [NumberField K]

def classWeight : ℝ :=
  (2 : ℝ)^(nrRealPlaces K + nrComplexPlaces K) / NumberField.Units.torsionOrder K

theorem classWeight_pos : 0 < classWeight K :=
  div_pos (by positivity) (Nat.cast_pos.mpr (NumberField.Units.torsionOrder_pos K))

def pointGaussian (u v : PlaceVector K) := Real.exp (-Real.pi * minkowskiSquare (u+v))

theorem point_trace (δ : ℝ) (u : PlaceVector K)
    (hs : Summable (fun p : Point K => pointGaussian K u (pointVector K δ p))) :
    orbitTrace (Powers K) (fun I : PositiveIdeal K => generatorVector I δ) u =
      classWeight K * ∑' p : Point K, pointGaussian K u (pointVector K δ p) := by
  have hn : (NumberField.Units.torsionOrder K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (NumberField.Units.torsionOrder_ne_zero K)
  rw [class_orbit_sum K δ _ hs, classWeight, ← mul_assoc, div_mul_cancel₀ _ hn,
    orbitTrace, ← tsum_mul_left]
  refine tsum_congr fun I => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [orbitWeight, zero_mul, Real.exp_zero, mul_one, pointGaussian, logAction_apply]
  rw [add_comm (unitPlaceVector _) u, add_assoc]

variable {J d : Type} [Fintype J] [Fintype d] [Nonempty d]

def frameTerm (A : LatticeFrame d) (t : ℝ) (n : NZ d) : ℝ :=
  Real.exp (-Real.pi * ‖scaleFrame A t (fun i => (n.val i : ℝ))‖^2)

theorem frameTerm_spec (A : LatticeFrame d) (t : ℝ) :
    Summable (frameTerm A t) ∧ (∑' n, frameTerm A t n) = latticeTheta (scaleFrame A t) - 1 := by
  constructor
  · have hs : Summable (fun m : d → ℤ =>
        Real.exp (-Real.pi * ‖scaleFrame A t (fun i => (m i : ℝ))‖^2)) := by
      apply Complex.summable_ofReal.mp
      simpa only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow,
        Complex.ofReal_exp] using (gaussian_series (scaleFrame A t)).1
    exact hs.comp_injective
      (show Function.Injective (fun n : NZ d => n.val) from Subtype.val_injective)
  · rw [scale_theta_eq]
    refine tsum_congr fun n => ?_
    unfold frameTerm
    rw [scaleFrame_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rfl

theorem classTheta_eq_frames (δ : ℝ) (A : J → logSpace K → LatticeFrame d)
    (e : J × NZ d ≃ Point K)
    (hv : ∀ t y j n, minkowskiSquare (archChart K (t,y) + pointVector K δ (e (j,n))) =
      ‖scaleFrame (A j y) t (fun i => (n.val i : ℝ))‖^2) (t : ℝ) :
    classTheta K δ t = classWeight K *
      ∫ y, ∑ j, (latticeTheta (scaleFrame (A j y) t) - 1) ∂unitHaar K := by
  rw [classTheta, generatorTrace, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  let u := archChart K (t,y)
  let f (p : Point K) := pointGaussian K u (pointVector K δ p)
  let h (p : J × NZ d) := frameTerm (A p.1 y) t p.2
  have he : f ∘ e = h := by
    funext p
    rcases p with ⟨j,n⟩
    change Real.exp (-Real.pi * minkowskiSquare
      (archChart K (t,y) + pointVector K δ (e (j,n)))) = _
    rw [hv]
    rfl
  have hh : Summable h := by
    refine (summable_prod_of_nonneg (f := h) (fun _ => (Real.exp_pos _).le)).mpr ?_
    exact ⟨fun j => (frameTerm_spec (A j y) t).1, summable_fintype _⟩
  have hs : Summable f := e.summable_iff.mp (he.symm ▸ hh)
  rw [point_trace K δ u hs]
  apply congrArg (fun z : ℝ => classWeight K * z)
  refine (e.tsum_eq f).symm.trans ?_
  change ∑' p, (f ∘ e) p = _
  rw [he, hh.tsum_prod, tsum_fintype]
  exact Finset.sum_congr rfl fun j _ => (frameTerm_spec (A j y) t).2

end
end FrontierPrime.Expanded.IdealOrbit
