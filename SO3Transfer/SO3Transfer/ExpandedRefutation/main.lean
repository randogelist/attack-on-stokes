import SO3Transfer.Spine.Catalogue

namespace SO3Transfer.Catalogue

/-- Failure of the universal transfer predicate over the concrete SO(3)
system. The source and target are both inhabited by dataQ_inhabited.
The existential conclusion below unfolds IsTransfer definitionally. -/
theorem expanded_refutation :
    ¬ (∀ {L : Type} [Field L] [NumberField L]
        (D : FunctorialityData L)
        (π : D.AutomorphicH),
        ∃ P : D.AutomorphicG,
        ∃ S : Set D.Place, S.Finite ∧
          ∀ v : D.Place, v ∉ S →
            D.unramifiedH v π →
            D.unramifiedG v P ∧
            D.lHom (D.satakeH v π)
              = D.satakeG v P) := by
  intro h
  obtain ⟨P, hP⟩ := h dataQ source
  exact dataQ_no_transfer P hP

/-- The unfolded result also has the local catalogue type. -/
example : ¬ Claim := expanded_refutation

end SO3Transfer.Catalogue
