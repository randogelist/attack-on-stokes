import LanglandsAssembly.AHVRPNTSharpCutoffClosure
import LanglandsAssembly.GrandRHHVRPacketCellReadout

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTHVRDirichletLaguerreBridge

open AHVRPNTSharpCutoff
open GrandRHArithmeticSkeleton
open GrandRHHVRPacketCellReadout

/--
A datum-level specialization identifying the automorphic von Mangoldt
coefficient with the literal Dirichlet AHVRPNT coefficient.
-/
structure DirichletLaguerreSpecialization
    (A : AutomorphicData) (D : A.Datum)
    {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop where
  vonMangoldt_eq :
    ∀ n : ℕ, A.vonMangoldt D n = twistCoeff χ n

/--
The Dirichlet prime-Laguerre term written directly in the same L-series term
used by the AHVRPNT finite prime sum, now evaluated at the Euler point s=3.
-/
def dirichletLaguerrePrimeTerm
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (k n : ℕ) : ℂ :=
  LSeries.term (twistCoeff χ) (3 : ℂ) n *
    (laguerreOne k (5 * Real.log (n : ℝ)) : ℂ)

/-- Finite Dirichlet Laguerre window. -/
def dirichletLaguerreWindow
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (k X : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 2 X, dirichletLaguerrePrimeTerm χ k n

/--
At n >= 2 the automorphic prime-Laguerre term is exactly the Dirichlet
AHVRPNT L-series term at s=3 times the same Laguerre weight.
-/
theorem primeLaguerreTerm_eq_dirichlet
    (A : AutomorphicData) (D : A.Datum)
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : DirichletLaguerreSpecialization A D χ)
    (k n : ℕ) (hn : 2 ≤ n) :
    primeLaguerreTerm A D k n =
      dirichletLaguerrePrimeTerm χ k n := by
  have hn0 : n ≠ 0 := by omega
  unfold primeLaguerreTerm dirichletLaguerrePrimeTerm
  rw [LSeries.term_of_ne_zero hn0]
  rw [S.vonMangoldt_eq n]
  simp only [Complex.cpow_natCast]
  ring

/-- Finite windows agree term-by-term under the coefficient specialization. -/
theorem primeLaguerreWindow_eq_dirichlet
    (A : AutomorphicData) (D : A.Datum)
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : DirichletLaguerreSpecialization A D χ)
    (k X : ℕ) :
    (∑ n ∈ Finset.Icc 2 X, primeLaguerreTerm A D k n) =
      dirichletLaguerreWindow χ k X := by
  unfold dirichletLaguerreWindow
  apply Finset.sum_congr rfl
  intro n hn
  exact primeLaguerreTerm_eq_dirichlet A D χ S k n
    (Finset.mem_Icc.mp hn).1

/--
The finite arithmetic quantity used by the HVR weighted-L2 receiver is,
under Dirichlet specialization, literally a pole Taylor coefficient minus
five times a finite transform of the AHVRPNT prime coefficients.
-/
theorem finitePrimeLaguerre_eq_dirichletWindow
    (A : AutomorphicData) (D : A.Datum)
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : DirichletLaguerreSpecialization A D χ)
    (k : ℕ) :
    finitePrimeLaguerre A D k =
      poleTaylorCoefficient A D k -
        5 * dirichletLaguerreWindow χ k (primeCutoff k) := by
  unfold finitePrimeLaguerre
  rw [primeLaguerreWindow_eq_dirichlet A D χ S k (primeCutoff k)]

/--
Consequently the historical HVR single-cell identity can be read directly as
an identity with the Dirichlet sharp prime window.
-/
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

/--
The common arithmetic coefficient is literally the same twist coefficient
used by the AHVRPNT sharp prime sum.
-/
theorem dirichletLaguerrePrimeTerm_uses_AHVRPNT_coefficient
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (k n : ℕ) :
    dirichletLaguerrePrimeTerm χ k n =
      LSeries.term (twistCoeff χ) (3 : ℂ) n *
        (laguerreOne k (5 * Real.log (n : ℝ)) : ℂ) :=
  rfl

#print axioms primeLaguerreTerm_eq_dirichlet
#print axioms primeLaguerreWindow_eq_dirichlet
#print axioms finitePrimeLaguerre_eq_dirichletWindow
#print axioms hvrPacketCell_eq_dirichletWindow

end AHVRPNTHVRDirichletLaguerreBridge
end LanglandsAssembly
