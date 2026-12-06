import LanglandsAssembly.AHVRArithmeticInput
import LanglandsAssembly.GrandRHArithmeticSkeleton

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTHVRDirichletLaguerreBridge

open AHVRPNTSharpCutoff
open GrandRHArithmeticSkeleton

/-!
# Literal finite Dirichlet--Laguerre identity

This module contains only the finite coefficient specialization and finite-sum
identities.  It deliberately avoids the sharp-reconstruction axiom and the HVR
packet stack.  The historical HVR single-cell readout is layered on top in
`AHVRPNTHVRDirichletLaguerreBridge`.
-/

/-- A datum-level specialization identifying the automorphic von Mangoldt
coefficient with the literal Dirichlet AHVR arithmetic coefficient. -/
structure DirichletLaguerreSpecialization
    (A : AutomorphicData) (D : A.Datum)
    {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop where
  vonMangoldt_eq :
    ∀ n : ℕ, A.vonMangoldt D n = twistCoeff χ n

/-- The Dirichlet prime-Laguerre term at the fixed Euler point `s = 3`. -/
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

/-- At `n ≥ 2`, the automorphic term is literally the Dirichlet L-series term
with the same Laguerre weight. -/
theorem primeLaguerreTerm_eq_dirichlet
    (A : AutomorphicData) (D : A.Datum)
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : DirichletLaguerreSpecialization A D χ)
    (k n : ℕ) (hn : 2 ≤ n) :
    primeLaguerreTerm A D k n =
      dirichletLaguerrePrimeTerm χ k n := by
  have hn0 : n ≠ 0 := by omega
  unfold primeLaguerreTerm dirichletLaguerrePrimeTerm
  rw [LSeries.term_of_ne_zero hn0, S.vonMangoldt_eq n]
  simpa only [Complex.cpow_ofNat]

/-- Finite windows agree term by term under the coefficient specialization. -/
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

/-- The automorphic finite prime-Laguerre quantity is exactly the literal
Dirichlet window under specialization. -/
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

/-- The common arithmetic coefficient is literally the sharp AHVR coefficient. -/
theorem dirichletLaguerrePrimeTerm_uses_AHVRPNT_coefficient
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (k n : ℕ) :
    dirichletLaguerrePrimeTerm χ k n =
      LSeries.term (twistCoeff χ) (3 : ℂ) n *
        (laguerreOne k (5 * Real.log (n : ℝ)) : ℂ) :=
  rfl

end AHVRPNTHVRDirichletLaguerreBridge
end LanglandsAssembly
