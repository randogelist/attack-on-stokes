import PARTIAL_SCHANUEL.DomainGeometry
import PARTIAL_SCHANUEL.MeromorphicFunctionField
import PARTIAL_SCHANUEL.BranchHolomorphy
import PARTIAL_SCHANUEL.ExponentialCompatibility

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


open NumberTheory.Frontdoor
open NumberTheory.FrontdoorSpecialisation2.Hyper

theorem branchFunction_meromorphic
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma) (hb : 2 ≤ b)
    (rho lambda : ℝ) (hlambda : 0 < lambda) (k : ℕ) :
    MeromorphicOn (branchFunction b sigma c rho lambda hlambda k)
      (branchDomain rho) :=
  (branchFunction_analytic b sigma c hb rho lambda hlambda k).meromorphicOn

theorem branchExponential_meromorphic
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma) (hb : 2 ≤ b)
    (rho lambda : ℝ) (hlambda : 0 < lambda) (k : ℕ) :
    MeromorphicOn
      (fun s => Complex.exp (branchFunction b sigma c rho lambda hlambda k s))
      (branchDomain rho) :=
  (branchExp_analytic b sigma c hb rho lambda hlambda k).meromorphicOn

theorem branchExponential_nonzero_in_field
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma) (hb : 2 ≤ b)
    (rho lambda : ℝ) (hlambda : 0 < lambda) (k : ℕ) :
    (⟨((fun s => Complex.exp
        (branchFunction b sigma c rho lambda hlambda k s)) :
        Germ (codiscreteWithin (branchDomain rho)) ℂ),
      MeromorphicOn.coe_mem_functionRing
        (branchExponential_meromorphic b sigma c hb rho lambda hlambda k)⟩ :
        branchMeromorphicField rho) ≠ 0 := by
  letI : Fact (IsConnected (branchDomain rho)) :=
    ⟨branchDomain_connected rho⟩
  letI : (codiscreteWithin (branchDomain rho)).NeBot :=
    branchDomain_codiscrete_neBot rho
  exact MeromorphicOn.FunctionRing.exponential_germ_ne_zero _
    (branchExponential_meromorphic b sigma c hb rho lambda hlambda k)

theorem branchExponential_differential_identity
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma) (hb : 2 ≤ b)
    (rho lambda : ℝ) (hlambda : 0 < lambda) (k : ℕ) :
    MeromorphicOn.FunctionRing.meromorphicDeriv
      (⟨((fun s => Complex.exp
        (branchFunction b sigma c rho lambda hlambda k s)) :
        Germ (codiscreteWithin (branchDomain rho)) ℂ),
      MeromorphicOn.coe_mem_functionRing
        (branchExponential_meromorphic b sigma c hb rho lambda hlambda k)⟩ :
        branchMeromorphicField rho) =
    (⟨((fun s => Complex.exp
        (branchFunction b sigma c rho lambda hlambda k s)) :
        Germ (codiscreteWithin (branchDomain rho)) ℂ),
      MeromorphicOn.coe_mem_functionRing
        (branchExponential_meromorphic b sigma c hb rho lambda hlambda k)⟩ :
        branchMeromorphicField rho) *
    MeromorphicOn.FunctionRing.meromorphicDeriv
      (⟨(branchFunction b sigma c rho lambda hlambda k :
        Germ (codiscreteWithin (branchDomain rho)) ℂ),
      MeromorphicOn.coe_mem_functionRing
        (branchFunction_meromorphic b sigma c hb rho lambda hlambda k)⟩ :
        branchMeromorphicField rho) := by
  letI : Fact (IsConnected (branchDomain rho)) :=
    ⟨branchDomain_connected rho⟩
  letI : (codiscreteWithin (branchDomain rho)).NeBot :=
    branchDomain_codiscrete_neBot rho
  exact MeromorphicOn.FunctionRing.exponential_derivative_germ
    (branchFunction b sigma c rho lambda hlambda k)
    (branchFunction_meromorphic b sigma c hb rho lambda hlambda k)
    (branchExponential_meromorphic b sigma c hb rho lambda hlambda k)

end NumberTheory.FrontdoorSpecialisation2.PartialSchanuel
