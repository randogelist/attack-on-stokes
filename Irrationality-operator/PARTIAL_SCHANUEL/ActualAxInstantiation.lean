import PARTIAL_SCHANUEL.ConcreteAxApplication
import PARTIAL_SCHANUEL.ActualDomainField
import PARTIAL_SCHANUEL.ConstantFieldPrelude
import PARTIAL_SCHANUEL.BranchHolomorphy
import PARTIAL_SCHANUEL.ModConstantIndependence

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

open NumberTheory.Frontdoor
open NumberTheory.FrontdoorSpecialisation2.Hyper

/-- The value observation as an element of the actual FDSP₂ meromorphic field. -/
def branchValueElement
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma) (hb : 2 ≤ b)
    (rho lambda : ℝ) (hlambda : 0 < lambda) (k : ℕ)
    (hconn : Fact (IsConnected (branchDomain rho)))
    (hne : (codiscreteWithin (branchDomain rho)).NeBot) :
    branchMeromorphicField rho := by
  letI := hconn
  letI := hne
  exact ⟨(branchFunction b sigma c rho lambda hlambda k :
      Germ (codiscreteWithin (branchDomain rho)) ℂ),
    MeromorphicOn.coe_mem_functionRing
      (branchFunction_meromorphic b sigma c hb rho lambda hlambda k)⟩

/-- The exponential observation as an element of the actual FDSP₂ meromorphic field. -/
def branchExponentialElement
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma) (hb : 2 ≤ b)
    (rho lambda : ℝ) (hlambda : 0 < lambda) (k : ℕ)
    (hconn : Fact (IsConnected (branchDomain rho)))
    (hne : (codiscreteWithin (branchDomain rho)).NeBot) :
    branchMeromorphicField rho := by
  letI := hconn
  letI := hne
  exact ⟨(fun s => Complex.exp
      (branchFunction b sigma c rho lambda hlambda k s) :
      Germ (codiscreteWithin (branchDomain rho)) ℂ),
    MeromorphicOn.coe_mem_functionRing
      (branchExponential_meromorphic b sigma c hb rho lambda hlambda k)⟩

/-- Conditional actual-domain Ax application. The only arithmetic input
left external to this adapter is rational independence modulo constants;
the constant field and exponential differential relation are supplied
by PS10 and PS09 respectively. -/
theorem actual_branch_ax_finite_observations
    (hAx : AxOneDerivationTheorem)
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma) (hb : 2 ≤ b)
    (rho lambda : ℝ) (hlambda : 0 < lambda)
    (n : ℕ) (hn : 0 < n) (κ : Fin n → ℕ)
    (hmod : ∀ q : Fin n → ℚ,
      (∑ i, (q i : ℂ) •
        branchValueElement b sigma c hb rho lambda hlambda (κ i)
          ⟨branchDomain_connected rho⟩ (branchDomain_codiscrete_neBot rho)) ∈
        Set.range (algebraMap ℂ (branchMeromorphicField rho)) → q = 0) :
    ∃ J : Finset (Fin n × Bool),
      J.card = n + 1 ∧
      AlgebraicIndependent ℂ
        (fun j : J.attach =>
          (if j.1.2 then
            branchExponentialElement b sigma c hb rho lambda hlambda (κ j.1.1)
              ⟨branchDomain_connected rho⟩ (branchDomain_codiscrete_neBot rho)
           else
            branchValueElement b sigma c hb rho lambda hlambda (κ j.1.1)
              ⟨branchDomain_connected rho⟩ (branchDomain_codiscrete_neBot rho))) := by
  let hconn : Fact (IsConnected (branchDomain rho)) := ⟨branchDomain_connected rho⟩
  let hne : (codiscreteWithin (branchDomain rho)).NeBot :=
    branchDomain_codiscrete_neBot rho
  letI := hconn
  letI := hne
  let K := branchMeromorphicField rho
  let D : Derivation ℂ K K := MeromorphicOn.FunctionRing.meromorphicDerivation
  let x : Fin n → K := fun i =>
    branchValueElement b sigma c hb rho lambda hlambda (κ i) hconn hne
  let y : Fin n → K := fun i =>
    branchExponentialElement b sigma c hb rho lambda hlambda (κ i) hconn hne
  have hconst : ∀ z : K, D z = 0 → ∃ a : ℂ, algebraMap ℂ K a = z := by
    intro z hz
    obtain ⟨a, ha⟩ := branchMeromorphicDeriv_constant_field rho z hz
    refine ⟨a, ?_⟩
    simpa [K, branchMeromorphicField] using ha.symm
  have hy : ∀ i, y i ≠ 0 := by
    intro i
    exact MeromorphicOn.FunctionRing.exponential_germ_ne_zero
      (branchFunction b sigma c rho lambda hlambda (κ i))
      (branchExponential_meromorphic b sigma c hb rho lambda hlambda (κ i))
  have hdy : ∀ i, D (y i) = y i * D (x i) := by
    intro i
    exact branchExponential_differential_identity
      b sigma c hb rho lambda hlambda (κ i)
  have hmod' : ∀ q : Fin n → ℚ,
      (∑ i, (q i : ℂ) • x i) ∈ Set.range (algebraMap ℂ K) → q = 0 := by
    simpa [K, x, D, branchValueElement] using hmod
  obtain ⟨J, hJcard, hJind⟩ :=
    ax_finite_observation_labels hAx D hconst n hn x y hy hdy hmod'
  let L := axGeneratedField x y
  let incl : L →ₐ[ℂ] K := IntermediateField.val (axGeneratedField x y)
  have hincl : Function.Injective incl := incl.injective
  have hJambient : AlgebraicIndependent ℂ
      (fun j : J.attach => incl (axGeneratedObservation x y j.1)) :=
    hJind.map' hincl
  have hobs : ∀ j : J.attach,
      incl (axGeneratedObservation x y j.1) =
        (if j.1.2 then y j.1.1 else x j.1.1) := by
    intro j
    cases h : j.1.2 <;> simp [axGeneratedObservation, axGeneratedField, incl, h]
  have hJambient' : AlgebraicIndependent ℂ
      (fun j : J.attach => if j.1.2 then y j.1.1 else x j.1.1) := by
    convert hJambient using 1
    funext j
    exact (hobs j).symm
  simpa [x, y, branchValueElement, branchExponentialElement, hconn, hne] using
    (show ∃ J : Finset (Fin n × Bool), J.card = n + 1 ∧
      AlgebraicIndependent ℂ
        (fun j : J.attach => if j.1.2 then y j.1.1 else x j.1.1)
      from ⟨J, hJcard, hJambient'⟩)

/-- Actual-domain Ax application with the mod-constant hypothesis reduced
to algebraic independence of the finite branch-value family. -/
theorem actual_branch_ax_finite_observations_of_value_independence
    (hAx : AxOneDerivationTheorem)
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma) (hb : 2 ≤ b)
    (rho lambda : ℝ) (hlambda : 0 < lambda)
    (n : ℕ) (hn : 0 < n) (κ : Fin n → ℕ)
    (hAIx : AlgebraicIndependent ℂ
      (fun i => branchValueElement b sigma c hb rho lambda hlambda (κ i)
        ⟨branchDomain_connected rho⟩ (branchDomain_codiscrete_neBot rho))) :
    ∃ J : Finset (Fin n × Bool),
      J.card = n + 1 ∧
      AlgebraicIndependent ℂ
        (fun j : J.attach =>
          (if j.1.2 then
            branchExponentialElement b sigma c hb rho lambda hlambda (κ j.1.1)
              ⟨branchDomain_connected rho⟩ (branchDomain_codiscrete_neBot rho)
           else
            branchValueElement b sigma c hb rho lambda hlambda (κ j.1.1)
              ⟨branchDomain_connected rho⟩ (branchDomain_codiscrete_neBot rho))) := by
  let hconn : Fact (IsConnected (branchDomain rho)) := ⟨branchDomain_connected rho⟩
  let hne : (codiscreteWithin (branchDomain rho)).NeBot :=
    branchDomain_codiscrete_neBot rho
  letI := hconn
  letI := hne
  let K := branchMeromorphicField rho
  let x : Fin n → K := fun i =>
    branchValueElement b sigma c hb rho lambda hlambda (κ i) hconn hne
  have hmod := algebraicIndependent_qLinearIndependent_mod_constants x hAIx
  exact actual_branch_ax_finite_observations hAx b sigma c hb rho lambda hlambda
    n hn κ (by simpa [K, x, branchValueElement, hconn, hne] using hmod)

end NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

end