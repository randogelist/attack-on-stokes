import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.SUBSPINE.ScalarTransfer_uncompiled

/-! Conditional AX06 main endpoint, with the exact existing FDSP2 output.
The generic upstream propositions make this work-check independent of
unfinished AX03–AX05 implementation imports. The ordinary AX06 adapter
instantiates them with the actual public contracts. -/

noncomputable section
namespace NumberTheory.FrontdoorSpecialisation2

theorem ax06_subspine_of_subaxioms
    (K : Type*) [Field K] [Algebra K ℂ]
    (sa01 : AX06_SA01_SIGNED_EXPANSION)
    (sa02 : AX06_SA02_LATE_DOMINANCE)
    (sa03 : AX06_SA03_OPTION_SCALAR_IDENTITY K) :
    ∀ b σ, 2 ≤ b → 0 < σ → σ < 1 → DirichletFiniteRelationFibers b σ K := by
  intro b σ hb hs ht
  exact ax06_subspine_option_fibers K sa03
    (ax06_subspine_affine_fibers sa01 sa02 b σ hb hs ht)

/-- The three upstream interfaces are abstract parameters here, not new
research assumptions. Instantiating them with AX03 output, AX04, AX05
makes the result definitionally the existing AX06 receiver. -/
theorem ax06_subspine_receiver
    (K : Type*) [Field K] [Algebra K ℂ] (A03 A04 A05 : Prop)
    (sa01 : A04 → A05 → AX06_SA01_SIGNED_EXPANSION)
    (sa02 : A03 → A04 → A05 → AX06_SA02_LATE_DOMINANCE)
    (sa03 : AX06_SA03_OPTION_SCALAR_IDENTITY K) :
    A03 → A04 → A05 →
      ∀ b σ, 2 ≤ b → 0 < σ → σ < 1 → DirichletFiniteRelationFibers b σ K := by
  intro h03 h04 h05
  exact ax06_subspine_of_subaxioms K (sa01 h04 h05) (sa02 h03 h04 h05) sa03

end NumberTheory.FrontdoorSpecialisation2
