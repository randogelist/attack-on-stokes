import FRONTIER_PRIME.Euler.ClassBasis

/-! Flatten the Euclidean mixed space with its original real and complex norms.
The adjustment by √2 at complex places is separate. -/
namespace FrontierPrime.Expanded.IdealOrbit
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory
open scoped Classical
set_option autoImplicit false
noncomputable section

variable (K : Type) [Field K] [NumberField K]

private def flatBasis : OrthonormalBasis (Coord K) ℝ (euclidean.mixedSpace K) :=
  (euclidean.stdOrthonormalBasis K).reindex (Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_basis (euclidean.stdOrthonormalBasis K).toBasis,
      euclidean.finrank, card_coord]))

def flatten : mixedSpace K ≃L[ℝ] EuclideanSpace ℝ (Coord K) :=
  (euclidean.toMixed K).symm.trans (flatBasis K).repr.toContinuousLinearEquiv

theorem flatten_norm_sq (x : mixedSpace K) :
    ‖flatten K x‖ ^ 2 = (∑ w : {w : InfinitePlace K // IsReal w}, ‖x.1 w‖ ^ 2) +
      (∑ w : {w : InfinitePlace K // IsComplex w}, ‖x.2 w‖ ^ 2) := by
  change ‖(flatBasis K).repr ((euclidean.toMixed K).symm x)‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] <;> rfl

theorem flatten_preserving : MeasurePreserving (flatten K) :=
  (flatBasis K).measurePreserving_repr.comp (euclidean.volumePreserving_toMixed_symm K)

end
end FrontierPrime.Expanded.IdealOrbit
