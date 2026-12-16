import CX_01_OZDI.Spine.R04i_AmbientBundle
import CX_01_OZDI.Spine.S02b_Separation

noncomputable section
namespace CX01OZDI

-- Candidate source; no elaboration performed.
theorem coordinateDerivation_eval_complex (h : OZDI.Statement)
    (i : Index) (p : Poly) :
    (coordinateDerivation h i (nativeEval p) : ℂ) = gradient p i := by
  change (nativeCoordinate i (nativeEval p) : ℂ) = _
  exact nativeCoordinate_eval h i p

theorem coordinate_eval_zero_outside_vars (h : OZDI.Statement)
    (p : Poly) (i : Index) (hi : i ∉ p.vars) :
    coordinateDerivation h i (nativeEval p) = 0 := by
  apply Subtype.ext
  change (coordinateDerivation h i (nativeEval p) : ℂ) = 0
  rw [coordinateDerivation_eval_complex h]
  by_contra hn
  exact hi (gradient_mem_vars p i hn)

theorem ambientDerivation_eval (h : OZDI.Statement)
    (w : Index → ℂ) (p : Poly) :
    ambientDerivation h w (nativeEval p) =
      ∑ i ∈ p.vars, w i * gradient p i := by
  classical
  change ambientWeighted h w (nativeEval p) = _
  rw [ambientWeighted_eq_sum h w _ p.vars
    (fun i hi => coordinate_eval_zero_outside_vars h p i hi)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [coordinateDerivation_eval_complex h]

theorem generatingDerivation_eval_finite (h : OZDI.Statement)
    (z : ℂ) (p : Poly) :
    generatingDerivation h z (nativeEval p) =
      ∑ i ∈ p.vars, resolventWeight z i * gradient p i :=
  ambientDerivation_eval h (resolventWeight z) p

end CX01OZDI
