import PARTIAL_SCHANUEL.BranchValueIndependence
import PARTIAL_SCHANUEL.PolynomialGermCompatibility

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

open NumberTheory.Frontdoor
open NumberTheory.FrontdoorSpecialisation2.Hyper
open scoped NumberTheory.FrontdoorSpecialisation2.Hyper

/-- The selected value/exponential observations as analytic functions on
the common branch domain. -/
def selectedBranchObservationFunction
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma)
    (rho lambda : ℝ) (hlambda : 0 < lambda)
    {n : ℕ} (κ : Fin n → ℕ) (j : Fin n × Bool) : ℂ → ℂ :=
  if j.2 then
    fun s => Complex.exp (branchFunction b sigma c rho lambda hlambda (κ j.1) s)
  else branchFunction b sigma c rho lambda hlambda (κ j.1)

/-- Conditional FDSP₂ specialization of the Ax finite-rank theorem,
transferred all the way back to the original right-half-plane germs. -/
theorem fdsp2_ax_finite_observation_germs
    (hAx : AxOneDerivationTheorem)
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma) (hb : 2 ≤ b)
    (rho lambda : ℝ) (hrho : 0 < rho) (hlambda : 0 < lambda)
    (n : ℕ) (hn : 0 < n) (κ : Fin n → ℕ) (hκ : Function.Injective κ) :
    ∃ J : Finset (Fin n × Bool),
      J.card = n + 1 ∧
      AlgebraicIndependent ℂ
        (fun j : J.attach => germ
          (selectedBranchObservationFunction b sigma c rho lambda hlambda κ j.1)) := by
  let hconn : Fact (IsConnected (branchDomain rho)) := ⟨branchDomain_connected rho⟩
  let hne : (codiscreteWithin (branchDomain rho)).NeBot :=
    branchDomain_codiscrete_neBot rho
  let K := branchMeromorphicField rho
  let x : Fin n → K := fun i =>
    branchValueElement b sigma c hb rho lambda hlambda (κ i) hconn hne
  let y : Fin n → K := fun i =>
    branchExponentialElement b sigma c hb rho lambda hlambda (κ i) hconn hne
  have hAIx : AlgebraicIndependent ℂ x :=
    branchValueElements_algebraicallyIndependent b sigma c hb rho lambda
      hrho hlambda n κ hκ
  obtain ⟨J, hJcard, hJind⟩ :=
    actual_branch_ax_finite_observations_of_value_independence
      hAx b sigma c hb rho lambda hlambda n hn κ hAIx
  let f : J.attach → ℂ → ℂ := fun j =>
    selectedBranchObservationFunction b sigma c rho lambda hlambda κ j.1
  have hf : ∀ j, AnalyticOnNhd ℂ (f j) (branchDomain rho) := by
    intro j
    cases h : j.1.2
    · simpa [f, selectedBranchObservationFunction, h] using
        branchFunction_analytic b sigma c hb rho lambda hlambda (κ j.1.1)
    · simpa [f, selectedBranchObservationFunction, h] using
        branchExp_analytic b sigma c hb rho lambda hlambda (κ j.1.1)
  let incl : K →ₐ[ℂ] Germ (codiscreteWithin (branchDomain rho)) ℂ :=
    (branchMeromorphicField rho).val
  have hAIcod : AlgebraicIndependent ℂ
      (fun j : J.attach => incl
        (if j.1.2 then y j.1.1 else x j.1.1)) :=
    hJind.map' incl.injective
  have hAIcod' : AlgebraicIndependent ℂ
      (fun j : J.attach => Filter.Germ.coeRingHom
        (codiscreteWithin (branchDomain rho)) (f j)) := by
    convert hAIcod using 1
    funext j
    cases h : j.1.2 <;> simp [f, selectedBranchObservationFunction, incl, x, y,
      branchValueElement, branchExponentialElement, h]
  have hAIright : AlgebraicIndependent ℂ
      (fun j : J.attach => germ (f j)) :=
    (analytic_germ_algebraicIndependent_iff
      (branchDomain_connected rho) (branchDomain_open rho)
      (branchDomain_eventually_rightHalf rho) f hf).mpr hAIcod'
  exact ⟨J, hJcard, by simpa [f] using hAIright⟩

end NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

end