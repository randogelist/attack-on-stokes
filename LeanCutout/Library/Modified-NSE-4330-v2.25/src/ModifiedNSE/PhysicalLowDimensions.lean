import ModifiedNSE.MonsterTheorem
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

/-! Physical periodic solutions in dimensions zero and one. -/

set_option autoImplicit false

namespace ModifiedNSE
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Periodic

/-- The identically zero velocity and pressure solve the physical equation in every dimension. -/
theorem regular_zero (d : ℕ) (ν : ℝ) : Regular ν (0 : Physical.Field d) := by
  refine ⟨(fun _ _ => (0 : Space d)), (fun _ _ => (0 : ℝ)), ?_⟩
  intro T _
  refine ⟨rfl, contDiffOn_const, contDiffOn_const, ?_, ?_, ?_, ?_⟩
  · intro t _ x i
    simp [coordinateDerivative]
  · intro t _ x
    simp [divergence, coordinateDerivative]
  · intro t _
    exact integral_zero _ _
  · intro t _
    exact integral_zero _ _

/-- Smooth solenoidal data in dimension one are constant, hence vanish at zero mean. -/
theorem eq_zero_of_admissible_one (a : Physical.Field 1) (ha : Admissible a) : a = 0 := by
  let point : ℝ → Torus 1 := fun r _ => (r : UnitAddCircle)
  let f : ℝ → ℝ := fun r => a (point r) 0
  let line : ℝ →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ ℝ)
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).symm
  have hs : ContDiff ℝ ∞ f :=
    (EuclideanSpace.proj (0 : Fin 1) : Space 1 →L[ℝ] ℝ).contDiff.comp
      ((ha.1.comp e.contDiff).comp line.contDiff)
  have hpath (r s : ℝ) :
      Function.update (point r) (0 : Fin 1) (point r 0 + (s : UnitAddCircle)) =
        point (r + s) := by
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    simp [point, AddCircle.coe_add]
  have hd (r : ℝ) : deriv f r = 0 := by
    have h := ha.2.1 (point r)
    rw [divergence, Fin.sum_univ_one, coordinateDerivative] at h
    simp_rw [hpath] at h
    change deriv (fun s : ℝ => f (r + s)) 0 = 0 at h
    simpa only [deriv_comp_const_add, add_zero] using h
  have hconst (x : Torus 1) : a x = a (point 0) := by
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (x 0)
    have hx : point r = x := by
      funext i
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      exact hr
    rw [← hx]
    apply PiLp.ext
    intro i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    exact is_const_of_deriv_eq_zero (hs.differentiable (by simp)) hd r 0
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
    have hc : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simpa only [ENNReal.ofReal_one, one_smul] using
        (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
    rw [hc]
    infer_instance
  have hfun : a = (fun _ => a (point 0)) := funext hconst
  have hz : a (point 0) = 0 := by
    calc
      a (point 0) = ∫ _x : Torus 1, a (point 0) := by
        rw [integral_const, probReal_univ, one_smul]
      _ = ∫ x : Torus 1, a x := congrArg (fun g : Physical.Field 1 => ∫ x, g x) hfun.symm
      _ = 0 := ha.2.2
  exact funext (fun x => (hconst x).trans hz)

end Periodic

/-- In dimensions zero and one the physical equality holds at each viscosity. -/
theorem regular_eq_smoothData_of_le_one (d : ℕ) (hd : d ≤ 1) (ν : ℝ) :
    {a : Physical.Field d | Periodic.Regular ν a} = ViscosityUnion.smoothData d := by
  ext a
  constructor
  · exact Monster.admissible_of_regular
  · intro ha
    have hz : a = 0 := by
      interval_cases d
      · funext x
        exact PiLp.ext (fun i : Fin 0 => Fin.elim0 i)
      · exact Periodic.eq_zero_of_admissible_one a ha
    rw [hz]
    exact Periodic.regular_zero d ν

/-- The viscosity union covers every physical datum in dimensions zero and one. -/
theorem monster_theorem_regular_of_le_one (d : ℕ) (hd : d ≤ 1) :
    (⋃ v : {ν : ℝ // 0 < ν}, {a : Physical.Field d | Periodic.Regular v.val a}) =
      ViscosityUnion.smoothData d := by
  ext a
  constructor
  · intro ha
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp ha
    exact Monster.admissible_of_regular hv
  · intro ha
    apply Set.mem_iUnion.mpr
    refine ⟨⟨1, zero_lt_one⟩, ?_⟩
    exact (regular_eq_smoothData_of_le_one d hd 1).symm ▸ ha

end
end ModifiedNSE
