import CInfSmall.Assembly

/-!
C_INF_SIGMA_ZERO_SMALL_GLOBAL_REGULARITY -- conditional physical root.
STATUS = A_TIER_CANDIDATE.
COMPILER = external native Windows Lean 4.33.0 with cached Mathlib.
AnalyticEndpoints remains an explicit, unconstructed argument.
UNCONDITIONAL_PHYSICAL_ROOT = NOT_PROVED.
-/

set_option autoImplicit false
set_option Elab.async true

open scoped ENNReal
namespace CInfSmall
noncomputable section

/-- The root retains every analytic premise through the endpoint argument. -/
theorem C_INF_SIGMA_ZERO_SMALL_GLOBAL_REGULARITY_OF_ENDPOINTS
    (C3 C6 : ℝ) (A : AnalyticEndpoints C3 C6)
    (ν : ℝ) (hν : 0 < ν) (u0 : Field)
    (hsmall : SmallDatum ν C3 u0) : GlobalConclusion ν u0 := by
  obtain ⟨F⟩ := A.localExistence ν u0 hν hsmall.1
  let P : PhysicalData F := A.physical hν hsmall.1 F
  let S : SobolevData P C3 C6 := A.sobolev hν hsmall.1 F P
  have hSerrin : FiniteSerrinControl F :=
    flow_finite_serrin_control hν A.C3_pos P S hsmall.2
  have hglobal : F.horizon = ⊤ :=
    A.serrinContinuation hν hsmall.1 F hSerrin
  have hEvolution : GlobalEvolution ν u0 F.u F.p :=
    global_evolution_of_infinite_horizon F hglobal
  have hTrace : StrongSobolevTrace F.u u0 := A.smoothTrace hν hsmall.1 F hglobal
  exact ⟨F.u, F.p, hEvolution, hTrace,
    A.weakStrong hν F hEvolution hTrace hSerrin⟩

theorem frozen_root_of_analytic_endpoints
    (C3 C6 : ℝ) (A : AnalyticEndpoints C3 C6) : FrozenRoot C3 := by
  intro ν hν u0 hsmall
  exact C_INF_SIGMA_ZERO_SMALL_GLOBAL_REGULARITY_OF_ENDPOINTS
    C3 C6 A ν hν u0 hsmall

end
end CInfSmall

#print axioms CInfSmall.C_INF_SIGMA_ZERO_SMALL_GLOBAL_REGULARITY_OF_ENDPOINTS
#print axioms CInfSmall.frozen_root_of_analytic_endpoints
