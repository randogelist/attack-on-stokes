import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.subspine.SubAxioms_uncompiled

/-! Isolated conditional AX03 endpoint. It imports the frozen receiver and
its five sub-axiom propositions, not the unfinished direct proof providers. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- Assemble the exact existing AX03 implication from five explicit
sub-axiom arguments. The mathematical sub-axioms are not discharged here. -/
theorem AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT_of_subaxioms
    (h01 : AX03_SUBAX_01)
    (h02 : AX03_SUBAX_02)
    (h03 : AX03_SUBAX_03)
    (h04 : AX03_SUBAX_04)
    (h05 : AX03_SUBAX_05) :
    AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT := by
  intro hind hzero g hg
  obtain ⟨N, hN, hne, hbelow⟩ := h01 hind hzero g hg
  have hrem := h04 h02 h03 g N hN hbelow
  have hlower := h05 g N hN hne hrem
  exact ⟨N, hN, hne, hbelow, hrem, hlower⟩

end NumberTheory.FrontdoorSpecialisation2
