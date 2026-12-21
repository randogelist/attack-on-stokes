import FRONTIER_PRIME.Euler.ClassBasis
import FRONTIER_PRIME.Euler.UnitOrbits
import FRONTIER_PRIME.Euler.ArchChart

/-! Multiplication by a unit permutes the nonzero integer coordinates in
each ideal. In logarithmic coordinates it is precisely a translation. -/
namespace FrontierPrime.Expanded.IdealOrbit
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
set_option autoImplicit false
noncomputable section

variable (K : Type) [Field K] [NumberField K] (C : ClassGroup (𝓞 K))

def unitPoint (e : (𝓞 K)ˣ) (n : NZ (Coord K)) : (inverseClassRep K C).val :=
  ⟨e.val * (pointAt K C n).val,
    Ideal.mul_mem_left _ _ (pointAt K C n).property⟩

def unitIndex (e : (𝓞 K)ˣ) (n : NZ (Coord K)) : NZ (Coord K) :=
  ⟨(classBasis K C).equivFun (unitPoint K C e n), by
    intro he
    have hz : unitPoint K C e n = 0 :=
      (classBasis K C).equivFun.injective (he.trans (map_zero _).symm)
    exact mul_ne_zero e.ne_zero (pointAt_nonzero K C n) (congrArg Subtype.val hz)⟩

theorem pointAt_unitIndex (e : (𝓞 K)ˣ) (n : NZ (Coord K)) :
    (pointAt K C (unitIndex K C e n)).val = e.val * (pointAt K C n).val :=
  congrArg Subtype.val ((classBasis K C).equivFun.symm_apply_apply (unitPoint K C e n))

theorem unitIndex_leftInverse (e : (𝓞 K)ˣ) :
    Function.LeftInverse (unitIndex K C e⁻¹) (unitIndex K C e) := by
  intro n
  apply Subtype.ext
  apply (classBasis K C).equivFun.symm.injective
  apply Subtype.ext
  change (pointAt K C (unitIndex K C e⁻¹ (unitIndex K C e n))).val = (pointAt K C n).val
  rw [pointAt_unitIndex, pointAt_unitIndex, ← mul_assoc, Units.inv_mul, one_mul]

def unitPermutation (e : (𝓞 K)ˣ) : Equiv.Perm (NZ (Coord K)) where
  toFun := unitIndex K C e
  invFun := unitIndex K C e⁻¹
  left_inv := unitIndex_leftInverse K C e
  right_inv := by
    intro n
    simpa only [inv_inv] using unitIndex_leftInverse K C e⁻¹ n

def latticeLog (δ : ℝ) (n : NZ (Coord K)) :=
  pointVector K δ (classPointEquiv K (C,n))

theorem latticeLog_unit (δ : ℝ) (e : (𝓞 K)ˣ) (n : NZ (Coord K)) :
    latticeLog K C δ (unitPermutation K C e n) =
      unitPlaceVector e + latticeLog K C δ n := by
  let c := Real.exp (δ / 2) * Ideal.absNorm (inverseClassRep K C).val
  have hn : ((pointAt K C n).val : K) ≠ 0 :=
    (Subalgebra.coe_eq_zero _).not.mpr (pointAt_nonzero K C n)
  change normalizedLogs ((pointAt K C (unitIndex K C e n)).val : K) c = _
  rw [pointAt_unitIndex]
  exact normalizedLogs_unit_mul e hn c

theorem translate_unit (g : unitLattice K) :
    ∃ e : (𝓞 K)ˣ, ∀ (t : ℝ) (y : logSpace K),
      archChart K (t,g +ᵥ y) = unitPlaceVector e + archChart K (t,y) := by
  obtain ⟨u,_,hu⟩ := g.property
  have he : logEmbedding K (Additive.ofMul u.toMul) = g.val := hu
  refine ⟨u.toMul, fun t y => ?_⟩
  apply (archChart K).symm.injective
  rw [map_add, chart_unit, he, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  exact Prod.ext (zero_add t).symm rfl

end
end FrontierPrime.Expanded.IdealOrbit
