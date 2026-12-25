import Spine.PAP687.CollisionParseval

/-!
PAP-687 prelean: real norm form of collision-aware character Parseval.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- Real norm form retaining all residue-collision cross terms. -/
theorem collisionPacket_parseval_real
    {I : Type*} (q : ℕ) [NeZero q]
    (S : Finset I) (e : I → ZMod q) (u : I → ℂ)
    (hunit : ∀ i ∈ S, IsUnit (e i)) :
    (∑ χ : DirichletCharacter ℂ q,
      ‖collisionPacket q S e u χ‖ ^ 2) =
      (q.totient : ℝ) *
        ∑ i ∈ S, ∑ j ∈ S,
          if e i = e j then
            (star (u i) * u j).re else 0 := by
  apply Complex.ofReal_injective
  push_cast
  simpa only [Complex.star_def, Complex.conj_mul'] using
    collisionPacket_parseval_complex q S e u hunit

end Erdos687Jacobs.Spine.PAP687
