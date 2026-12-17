import PARTIAL_SCHANUEL.CountableExclusion
import PARTIAL_SCHANUEL.PolynomialCountability
import PARTIAL_SCHANUEL.PolynomialHolomorphy
import PARTIAL_SCHANUEL.BranchHolomorphy

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PairwisePartialSchanuel

open NumberTheory.Frontdoor
open NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

abbrev PairTest := ℕ × {P : MvPolynomial (Fin 2) ℚ // P ≠ 0}

/-- The two analytic observations for one branch index. -/
def pairObservation
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma)
    (rho lambda : ℝ) (hlambda : 0 < lambda) (k : ℕ) :
    Fin 2 → ℂ → ℂ
  | 0 => branchFunction b sigma c rho lambda hlambda k
  | 1 => fun s => Complex.exp
      (branchFunction b sigma c rho lambda hlambda k s)

/-- Every polynomial test in one pair is analytic on the common branch domain. -/
theorem pairPolynomial_analytic
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma) (hb : 2 ≤ b)
    (rho lambda : ℝ) (hlambda : 0 < lambda) (k : ℕ)
    (P : MvPolynomial (Fin 2) ℚ) :
    AnalyticOnNhd ℂ
      (fun s => MvPolynomial.aeval
        (fun i => pairObservation b sigma c rho lambda hlambda k i s) P)
      (branchDomain rho) := by
  apply rationalPolynomial_analytic
  intro i
  fin_cases i
  · exact branchFunction_analytic b sigma c hb rho lambda hlambda k
  · exact branchExp_analytic b sigma c hb rho lambda hlambda k

/-- All per-index rational polynomial tests form one countable analytic
family. The nontriviality premise is exactly the pairwise functional
independence obligation; it is deliberately not assumed to follow from
independence of the branch functions alone. -/
theorem pairwise_countable_specialization
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma) (hb : 2 ≤ b)
    (rho lambda : ℝ) (hlambda : 0 < lambda)
    (hNonzero : ∀ k : ℕ, ∀ P : MvPolynomial (Fin 2) ℚ,
      P ≠ 0 → ∃ s ∈ branchDomain rho,
        MvPolynomial.aeval
          (fun i => pairObservation b sigma c rho lambda hlambda k i s) P ≠ 0) :
    ∃ E : Set ℂ, E.Countable ∧ E ⊆ branchDomain rho ∧
      ∀ s ∈ branchDomain rho, s ∉ E →
        ∀ k : ℕ, ∀ P : MvPolynomial (Fin 2) ℚ,
          P ≠ 0 →
          MvPolynomial.aeval
            (fun i => pairObservation b sigma c rho lambda hlambda k i s) P ≠ 0 := by
  let T : Type := PairTest
  let g : T → ℂ → ℂ := fun t s =>
    MvPolynomial.aeval
      (fun i => pairObservation b sigma c rho lambda hlambda t.1 i s) t.2.1
  have hg : ∀ t : T, AnalyticOnNhd ℂ (g t) (branchDomain rho) := by
    intro t
    exact pairPolynomial_analytic b sigma c hb rho lambda hlambda t.1 t.2.1
  have hnon : ∀ t : T, (∃ s ∈ branchDomain rho, g t s ≠ 0) := by
    intro t
    exact hNonzero t.1 t.2.1 t.2.2
  obtain ⟨E, hE, hEU, hAvoid⟩ :=
    countable_nonzero_test_exclusion
      (branchDomain_connected rho) g hg hnon
  refine ⟨E, hE, hEU, ?_⟩
  intro s hs hne k P hP
  exact hAvoid s hs hne (k, ⟨P, hP⟩)

end NumberTheory.FrontdoorSpecialisation2.PairwisePartialSchanuel
