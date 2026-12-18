import PAdmissionOZIConditional.Spine.Statement

namespace PAdmissionOZIConditional

/-- An algebraic value of a nonconstant multivariate polynomial gives
a nonconstant polynomial relation among its input coordinates.

The proof composes the minimal polynomial with the observable. To show
the composition remains nonconstant, it detects a variable of positive
degree and views the multivariate polynomial as a univariate polynomial
over the polynomial ring in the remaining variables.
-/
theorem minimalPolynomialComposition_of_isAlgebraic :
    MinimalPolynomialComposition := by
  classical
  intro P hP hAlg
  have hnot : ¬ P.support ⊆ ({0} : Finset (ℕ →₀ ℕ)) := by
    intro hs
    apply hP
    refine ⟨P.coeff 0, ?_⟩
    have hmono :
        P = MvPolynomial.monomial 0 (P.coeff 0) :=
      MvPolynomial.eq_monomial_of_support_subset_singleton
        (fun d hd => Finset.mem_singleton.mp (hs hd))
    rw [hmono]
    simp
  obtain ⟨mexp, hmexp, hmexp0⟩ := Finset.not_subset.mp hnot
  have hmexpNe : mexp ≠ 0 := by
    simpa using hmexp0
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty.mpr hmexpNe
  have hmi : mexp i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hdegPos : 0 < P.degreeOf i :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero hmi)
      (MvPolynomial.le_degreeOf_of_mem_support i hmexp)

  let e : ℕ ≃ Option {b : ℕ // b ≠ i} := Equiv.optionSubtypeNe i
  let Popt : MvPolynomial (Option {b : ℕ // b ≠ i}) ℚ :=
    MvPolynomial.rename e.symm P
  let Puni : Polynomial (MvPolynomial {b : ℕ // b ≠ i} ℚ) :=
    MvPolynomial.optionEquivLeft ℚ {b : ℕ // b ≠ i} Popt

  have hPuniDegree : 0 < Puni.natDegree := by
    rw [Puni, MvPolynomial.natDegree_optionEquivLeft,
      MvPolynomial.degreeOf_rename_of_injective e.symm.injective]
    exact hdegPos

  let m : Polynomial ℚ := minpoly ℚ (oddZetaEval P)
  let Q : OddZetaPoly := Polynomial.aeval P m
  let ψ : OddZetaPoly →ₐ[ℚ]
      Polynomial (MvPolynomial {b : ℕ // b ≠ i} ℚ) :=
    (MvPolynomial.optionEquivLeft ℚ {b : ℕ // b ≠ i}).comp
      (MvPolynomial.rename e.symm)

  have hQmap : ψ Q = Polynomial.aeval Puni m := by
    simp [Q, Puni, Popt, ψ, m, Polynomial.aeval_def]

  have hmDegree : 0 < m.natDegree := by
    exact minpoly.natDegree_pos (IsAlgebraic.isIntegral hAlg)

  have hQdegree : 0 < (ψ Q).natDegree := by
    rw [hQmap, Polynomial.aeval_def, Polynomial.natDegree_comp]
    exact Nat.mul_pos hmDegree hPuniDegree

  have hQnonconstant : NonconstantObservable Q := by
    intro hconst
    obtain ⟨c, hc⟩ := hconst
    have hmap : ψ Q = Polynomial.C (MvPolynomial.C c) := by
      rw [hc]
      simp [ψ]
    rw [hmap] at hQdegree
    simp at hQdegree

  have hQeval : oddZetaEval Q = 0 := by
    change Polynomial.aeval (oddZetaEval P) m = 0
    simpa [m] using (minpoly.aeval ℚ (oddZetaEval P))

  exact ⟨Q, hQnonconstant, hQeval⟩

end PAdmissionOZIConditional
