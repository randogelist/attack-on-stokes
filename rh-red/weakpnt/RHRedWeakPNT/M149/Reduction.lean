import RHRedWeakPNT.M149.Closure
import RHRedWeakPNT.M149.GammaLower
import RHRedWeakPNT.M149.ZetaSlope
import RHRedWeakPNT.M149.EulerSlope

/-!
The forward argument uses two explicit analytic inputs and one Boolean
check. The implication from nonhalting to Dirichlet GRH has no inputs.
-/
set_option autoImplicit false
namespace GPArithmetic.M149

theorem characterEstimates : CharacterEstimates :=
  ⟨gammaLower, zetaSlope, eulerSlope⟩

theorem gridFormula_of_identities
    (hh : HadamardIdentity) (hp : DirichletLZerosOnLine → PerronEstimates)
    (h : DirichletLZerosOnLine) : GridFormula :=
  gridFormula_of_dirichlet hh characterEstimates (hp h) h

theorem blank_nonhalt_iff_dirichlet_of_identities
    (hh : HadamardIdentity) (hp : DirichletLZerosOnLine → PerronEstimates)
    (checks : Check.allRows = true) :
    (¬ Machine.HaltsOnBlank) ↔ DirichletLZerosOnLine :=
  ⟨dirichlet_of_blank_nonhalt, fun h =>
    (blank_nonhalt_iff_dirichlet_of_estimates hh characterEstimates (hp h) checks).mpr h⟩

#print axioms characterEstimates
#print axioms Machine.blank_nonhalt_iff_allGIGA
#print axioms dirichlet_of_blank_nonhalt
#print axioms blank_nonhalt_iff_dirichlet_of_identities
end GPArithmetic.M149
