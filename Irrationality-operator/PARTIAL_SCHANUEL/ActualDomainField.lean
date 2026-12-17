import PARTIAL_SCHANUEL.DomainGeometry
import PARTIAL_SCHANUEL.MeromorphicFunctionField

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

/-- The meromorphic function field on the actual FDSP₂ branch half-plane. -/
abbrev branchMeromorphicField (rho : ℝ) :=
  MeromorphicOn.functionRing ℂ ℂ (branchDomain rho)

/-- The generic meromorphic function field API applies to the actual
FDSP₂ domain: connectedness and nontriviality of its codiscrete filter
are supplied by DomainGeometry. -/
theorem branchMeromorphicField_isField (rho : ℝ) :
    Field (branchMeromorphicField rho) := by
  letI : Fact (IsConnected (branchDomain rho)) :=
    ⟨branchDomain_connected rho⟩
  letI : (codiscreteWithin (branchDomain rho)).NeBot :=
    branchDomain_codiscrete_neBot rho
  infer_instance

theorem branchMeromorphicField_nontrivial (rho : ℝ) :
    Nontrivial (branchMeromorphicField rho) := by
  letI : Fact (IsConnected (branchDomain rho)) :=
    ⟨branchDomain_connected rho⟩
  letI : (codiscreteWithin (branchDomain rho)).NeBot :=
    branchDomain_codiscrete_neBot rho
  infer_instance

end NumberTheory.FrontdoorSpecialisation2.PartialSchanuel
