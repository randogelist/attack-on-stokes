import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.subspine.SubAxioms_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.supplication_02.CubicMajorant_uncompiled

/-! Exact SUBAX02 adapter to the indexed initial proof. Prepared source only; native verification pending. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

theorem AX03_SUBAX_02_native : AX03_SUBAX_02 := by
  intro g
  exact ⟨ax03_majorant_hasSum g, ax03_relationCoefficient_norm_le g⟩

end NumberTheory.FrontdoorSpecialisation2
