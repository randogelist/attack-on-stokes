import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.RingTheory.MvPolynomial.Basic

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PairwisePartialSchanuel

/-- The finite exponential-polynomial independence lemma: distinct integer
frequencies with polynomial coefficients are linearly independent as
entire functions. This is a theorem target, not an axiom. -/
def ExpPolynomialIndependence : Prop :=
  ∀ (m : ℕ) (p : Fin (m + 1) → Polynomial ℂ),
    (∀ j, p j ≠ 0) →
    ¬ ∀ w : ℂ,
      (∑ j : Fin (m + 1),
        (Polynomial.eval w (p j)) * Complex.exp ((j.1 : ℂ) * w)) = 0

/-- The pairwise analytic independence target, stated separately from its
proof. It follows from open mapping, identity continuation, and
ExpPolynomialIndependence. -/
def AnalyticPairExpIndependence (U : Set ℂ) : Prop :=
  ∀ (f : ℂ → ℂ),
    AnalyticOnNhd ℂ f U → IsPreconnected U →
    (¬ ∃ c : ℂ, ∀ z ∈ U, f z = c) →
    AlgebraicIndependent ℂ
      (fun i : Fin 2 => fun z : ℂ => if i = 0 then f z else Complex.exp (f z))

/-- The open mapping half of the proof: a nonconstant analytic function on
a preconnected domain maps open subsets of its domain to open sets. -/
theorem analytic_nonconstant_open_map
    {U : Set ℂ} (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (hU : IsPreconnected U)
    (hnc : ¬ ∃ c : ℂ, ∀ z ∈ U, f z = c) :
    ∀ s ⊆ U, IsOpen s → IsOpen (f '' s) := by
  obtain hconst | hopen := hf.is_constant_or_isOpen hU
  · exact (hnc hconst).elim
  · exact hopen

/-- The analytic composition is entire. -/
theorem expPolynomial_analytic
    (P : MvPolynomial (Fin 2) ℂ) :
    AnalyticOnNhd ℂ
      (fun w : ℂ => MvPolynomial.eval₂ (fun c : ℂ => c)
        (fun i => if i = 0 then w else Complex.exp w) P) Set.univ := by
  fun_prop

end NumberTheory.FrontdoorSpecialisation2.PairwisePartialSchanuel
