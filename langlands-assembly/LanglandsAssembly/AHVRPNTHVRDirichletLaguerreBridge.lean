import LanglandsAssembly.DirichletLaguerreFiniteIdentity
import LanglandsAssembly.GrandRHHVRPacketCellReadout

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTHVRDirichletLaguerreBridge

open GrandRHArithmeticSkeleton
open GrandRHHVRPacketCellReadout

/-!
# Historical HVR readout of the finite Dirichlet--Laguerre identity

The literal finite coefficient identities live in
`DirichletLaguerreFiniteIdentity`. This module adds only the HVR packet-cell
readout, keeping the finite arithmetic core independent of the HVR stack and
of the sharp-reconstruction axiom.
-/

/-- The historical HVR single-cell identity can be read directly as the
literal Dirichlet prime window. -/
theorem hvrPacketCell_eq_dirichletWindow
    (A : AutomorphicData)
    (L : AutomorphicHVRPacketCellReadout A)
    (D : A.Datum)
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : DirichletLaguerreSpecialization A D χ)
    (k : ℕ) :
    L.packet D k 0 =
      poleTaylorCoefficient A D k -
        5 * dirichletLaguerreWindow χ k (primeCutoff k) := by
  rw [L.cell_eq D k]
  exact finitePrimeLaguerre_eq_dirichletWindow A D χ S k

#print axioms primeLaguerreTerm_eq_dirichlet
#print axioms primeLaguerreWindow_eq_dirichlet
#print axioms finitePrimeLaguerre_eq_dirichletWindow
#print axioms hvrPacketCell_eq_dirichletWindow

end AHVRPNTHVRDirichletLaguerreBridge
end LanglandsAssembly
