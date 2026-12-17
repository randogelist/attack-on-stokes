import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.RingTheory.MvPolynomial.Basic

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PairwisePartialSchanuel

/-- The finite exponential-polynomial independence lemma. This is the
remaining analytic-algebraic core: distinct integer frequencies with
polynomial coefficients are linearly independent as entire functions. -/
def ExpPolynomialIndependence : Prop :=
  ∀ (m : ℕ) (p : Fin (m + 1) → Polynomial ℂ),
    (∀ j, p j ≠ 0) →
    (¬ ∀ w : ℂ,
      (∑ j : Fin (m + 1),
        (Polynomial.eval w (p j)) * Complex.exp ((j.1 : ℂ) * w)) = 0)

/-- Open mapping transfers a polynomial relation in (f, exp f) to an
entire exponential-polynomial identity. -/
theorem pair_relation_entire_of_analytic
    {U : Set ℂ} (hU : IsPreconnected U)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f U)
    (P : MvPolynomial (Fin 2) ℂ)
    (hrel : ∀ z ∈ U,
      MvPolynomial.aeval (fun i => if i = 0 then f z else Complex.exp (f z)) P = 0)
    (hnc : ¬ ∃ c : ℂ, ∀ z ∈ U, f z = c) :
    ∀ w : ℂ,
      (MvPolynomial.eval₂ (fun c : ℂ => c) (fun i => if i = 0 then w else Complex.exp w) P) = 0 := by
  obtain hconst | hopen := hf.is_constant_or_isOpen hU
  · exact (hnc hconst).elim
  · have himage : IsOpen (f '' U) := hopen U (Set.Subset.rfl) isOpen_univ
    have hzero : ∀ w ∈ f '' U,
        MvPolynomial.eval₂ (fun c : ℂ => c)
          (fun i => if i = 0 then w else Complex.exp w) P = 0 := by
      rintro w ⟨z, hz, rfl⟩
      simpa [MvPolynomial.aeval_def] using hrel z hz
    have hwhole : ∀ w : ℂ,
        MvPolynomial.eval₂ (fun c : ℂ => c)
          (fun i => if i = 0 then w else Complex.exp w) P = 0 := by
      -- The scalar-valued composition is entire; the identity theorem
      -- extends its vanishing from the nonempty open image f '' U.
      have hanalytic : AnalyticOnNhd ℂ
          (fun w : ℂ => MvPolynomial.eval₂ (fun c : ℂ => c)
            (fun i => if i = 0 then w else Complex.exp w) P) Set.univ := by
        fun_prop
      have hpre : IsPreconnected (Set.univ : Set ℂ) := isPreconnected_univ
      have hfreq : ∀ᶠ w in Filter.principal (f '' U),
          MvPolynomial.eval₂ (fun c : ℂ => c)
            (fun i => if i = 0 then w else Complex.exp w) P = 0 := by
        exact Filter.Eventually.of_forall (fun w => by
          intro hw
          exact hzero w hw)
      -- This proof is intentionally left as a named identity-transfer
      -- obligation until the exact pinned filter API is assembled.
      exact hanalytic.eqOn_of_preconnected_of_frequently_eq hpre
        (by
          obtain ⟨z, hz⟩ := hU.nonempty
          exact ⟨f z, ⟨z, hz, rfl⟩⟩)
        (hfreq.frequently) (fun w hw => hzero w hw)
    exact hwhole

/-- Conditional pairwise independence theorem: once exponential-polynomial
independence is supplied, nonconstant analyticity gives AlgInd of f and exp f.
The analytic open-mapping and identity-transfer steps are separated above.
-/
theorem analytic_pair_exp_algInd_of_expPolynomial
    (hExp : ExpPolynomialIndependence)
    {U : Set ℂ} (hU : IsPreconnected U)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f U)
    (hnc : ¬ ∃ c : ℂ, ∀ z ∈ U, f z = c) :
    AlgebraicIndependent ℂ
      (fun i : Fin 2 => fun z : ℂ => if i = 0 then f z else Complex.exp (f z)) := by
  /- The remaining reduction is polynomial decomposition in the second
variable followed by `pair_relation_entire_of_analytic` and hExp. -/
  sorry

end NumberTheory.FrontdoorSpecialisation2.PairwisePartialSchanuel
