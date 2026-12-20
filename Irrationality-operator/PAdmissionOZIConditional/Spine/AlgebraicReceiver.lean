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
  have hvars : P.vars ≠ ∅ :=
    fun h => hP ⟨P.coeff 0, MvPolynomial.vars_eq_empty_iff_eq_C.mp h⟩
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hvars
  let B := MvPolynomial {b : ℕ // b ≠ i} ℚ
  let ψ : OddZetaPoly →ₐ[ℚ] Polynomial B :=
    (MvPolynomial.optionEquivLeft ℚ {b : ℕ // b ≠ i}).toAlgHom.comp
      (MvPolynomial.rename (Equiv.optionSubtypeNe i).symm)
  have hPdegree : 0 < (ψ P).natDegree := by
    have hdeg : 0 < P.degreeOf i :=
      Nat.pos_of_ne_zero (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi)
    rw [MvPolynomial.degreeOf_eq_natDegree] at hdeg
    exact hdeg

  let m : Polynomial ℚ := minpoly ℚ (oddZetaEval P)
  let Q : OddZetaPoly := Polynomial.aeval P m
  have hQmap : ψ Q = (m.map (algebraMap ℚ B)).comp (ψ P) := by
    rw [Polynomial.comp_eq_aeval, ← Polynomial.aeval_eq_aeval_map
      (IsScalarTower.algebraMap_eq ℚ B (Polynomial B)).symm]
    exact (Polynomial.aeval_algHom_apply ψ P m).symm
  have hQdegree : 0 < (ψ Q).natDegree := by
    rw [hQmap, Polynomial.natDegree_comp, Polynomial.natDegree_map]
    exact Nat.mul_pos (minpoly.natDegree_pos hAlg.isIntegral) hPdegree

  have hQnonconstant : NonconstantObservable Q := by
    intro hconst
    obtain ⟨c, hc⟩ := hconst
    have hmap : ψ Q = Polynomial.C (MvPolynomial.C c) := by
      rw [hc]
      exact ψ.commutes c
    rw [hmap] at hQdegree
    simp at hQdegree

  have hQeval : oddZetaEval Q = 0 :=
    (Polynomial.aeval_algHom_apply oddZetaEval P m).symm.trans
      (minpoly.aeval ℚ (oddZetaEval P))

  exact ⟨Q, hQnonconstant, hQeval⟩

end PAdmissionOZIConditional
