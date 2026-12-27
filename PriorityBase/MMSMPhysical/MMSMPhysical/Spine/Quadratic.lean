import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic.Abel

/-!
The quadratic graph has an open range if its differential is a continuous
linear equivalence at every point. The midpoint identity also gives global
injectivity. Neither statement asserts that the range is the whole space.
-/

set_option autoImplicit false

namespace MMSMPhysical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Invertibility of the differential gives local openness on the Banach space. -/
theorem quadratic_isOpenMap [CompleteSpace X]
    (Q : X →L[ℝ] X →L[ℝ] X) (L : X → (X ≃L[ℝ] X))
    (hL : ∀ v w, L v w = w - (Q v w + Q w v)) :
    IsOpenMap (fun x : X => x - Q x x) := by
  refine isOpenMap_of_hasStrictFDerivAt_equiv (f' := L) ?_
  intro x
  have hid : HasStrictFDerivAt (fun y : X => y) (ContinuousLinearMap.id ℝ X) x :=
    hasStrictFDerivAt_id x
  have hD : (L x : X →L[ℝ] X) = ContinuousLinearMap.id ℝ X -
      (Q.precompR X x (ContinuousLinearMap.id ℝ X) +
       Q.precompL X (ContinuousLinearMap.id ℝ X) x) := by
    apply ContinuousLinearMap.ext
    intro w
    exact hL x w
  have hq := Q.hasStrictFDerivAt_of_bilinear hid hid
  change HasStrictFDerivAt (fun y : X => y - Q y y) (L x : X →L[ℝ] X) x
  rw [hD]
  exact hid.sub hq

/-- The derivative at the midpoint sends the input difference to the
output difference, even when the bilinear map is not symmetric. -/
theorem quadratic_injective
    (Q : X →L[ℝ] X →L[ℝ] X) (L : X → (X ≃L[ℝ] X))
    (hL : ∀ v w, L v w = w - (Q v w + Q w v)) :
    Function.Injective (fun x : X => x - Q x x) := by
  intro x y he
  change x - Q x x = y - Q y y at he
  let m := (2 : ℝ)⁻¹ • (x + y)
  have hdouble : Q (x + y) (x - y) + Q (x - y) (x + y) =
      (2 : ℝ) • (Q x x - Q y y) := by
    simp only [map_add, map_sub, add_apply, sub_apply, two_smul]
    abel
  have hmid : Q m (x - y) + Q (x - y) m = Q x x - Q y y := by
    simp only [m, map_smul, smul_apply]
    rw [← smul_add, hdouble, inv_smul_smul₀ two_ne_zero]
  have hzero : L m (x - y) = 0 := by
    calc
      L m (x - y) = (x - y) - (Q x x - Q y y) := by rw [hL, hmid]
      _ = (x - Q x x) - (y - Q y y) := by abel
      _ = 0 := sub_eq_zero.mpr he
  exact sub_eq_zero.mp ((L m).injective (hzero.trans (map_zero (L m)).symm))

end MMSMPhysical
