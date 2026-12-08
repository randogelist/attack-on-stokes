import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.SUBSPINE.SubAxioms_uncompiled

/-! SA01 + SA02 imply separation for sufficiently late first differences. -/

noncomputable section
namespace NumberTheory.FrontdoorSpecialisation2

theorem ax06_subspine_late_separation
    (sa01 : AX06_SA01_SIGNED_EXPANSION)
    (sa02 : AX06_SA02_LATE_DOMINANCE)
    (b : ℕ) (σ : ℝ) (hb : 2 ≤ b) (hs : 0 < σ) (ht : σ < 1)
    (g : DirichletLIndex →₀ ℂ) (hg : g ≠ 0) :
    ∃ J : ℕ, ∀ (c d : FrontdoorCode b σ) (j : ℕ),
      J ≤ j → c.1 j ≠ d.1 j →
      (∀ n : ℕ, n < j → c.1 n = d.1 n) →
      dirichletAffineValue b σ g d ≠ dirichletAffineValue b σ g c := by
  obtain ⟨J, hJ⟩ := sa02 b σ hb hs ht g hg
  refine ⟨J, ?_⟩
  intro c d j hj hne hpre heq
  have hexp := sa01 b σ hb hs ht g c d j hpre
  rw [heq, sub_self] at hexp
  have hzero : ax06SubspineTerm g c d j + ax06SubspineTail g c d j = 0 :=
    hexp.symm
  have hneg : ax06SubspineTerm g c d j = -ax06SubspineTail g c d j :=
    eq_neg_of_add_eq_zero_left hzero
  have hlt := hJ c d j hj hne
  rw [hneg, norm_neg] at hlt
  exact (lt_irrefl _) hlt

end NumberTheory.FrontdoorSpecialisation2
