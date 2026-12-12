import KTheta6N.Spine.FourthHighCluster

/-!
# Power reduction modulo the node polynomial

Candidate for the external Lean build and theorem-level axiom audit. This
file constructs the integer power-reduction matrix needed for arbitrary
generalized alternants. It does not assume that the nodes are distinct and
does not assert a high-prime determinant or rate budget.
-/

open Polynomial Finset
open scoped BigOperators

namespace KTheta.HighMonicCertificate
noncomputable section

/-- The monic polynomial whose listed roots are precisely the chosen nodes,
counting repeated labels in the product. -/
def nodePolynomial (m : ℕ) (x : Fin m → ℤ) : ℤ[X] :=
  ∏ i : Fin m, ((X : ℤ[X]) + C (-x i))

theorem nodePolynomial_monic (m : ℕ) (x : Fin m → ℤ) :
    (nodePolynomial m x).Monic := by
  unfold nodePolynomial
  exact Polynomial.monic_prod_of_monic _ _ (fun i _ => monic_X_add_C _)

theorem nodePolynomial_degree (m : ℕ) (x : Fin m → ℤ) :
    (nodePolynomial m x).natDegree = m := by
  unfold nodePolynomial
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => monic_X_add_C _)]
  simp only [Polynomial.natDegree_X_add_C]
  simp

theorem nodePolynomial_eval (m : ℕ) (x : Fin m → ℤ) (i : Fin m) :
    (nodePolynomial m x).eval (x i) = 0 := by
  unfold nodePolynomial
  simp only [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

theorem nodePolynomial_ne_one (m : ℕ) (x : Fin m → ℤ) (hm : 0 < m) :
    nodePolynomial m x ≠ 1 := by
  intro h
  have hd := congrArg Polynomial.natDegree h
  rw [nodePolynomial_degree] at hd
  simp only [Polynomial.natDegree_one] at hd
  omega

/-- The remainder of the j-th selected monomial after monic reduction. -/
def reducedPower (m : ℕ) (x : Fin m → ℤ) (e : ℕ) : ℤ[X] :=
  (X : ℤ[X])^e %ₘ nodePolynomial m x

theorem reducedPower_degree (m : ℕ) (x : Fin m → ℤ) (e : ℕ)
    (hm : 0 < m) : (reducedPower m x e).natDegree < m := by
  have h := Polynomial.natDegree_modByMonic_lt ((X : ℤ[X])^e)
    (nodePolynomial_monic m x) (nodePolynomial_ne_one m x hm)
  simpa only [reducedPower, nodePolynomial_degree] using h

theorem reducedPower_eval (m : ℕ) (x : Fin m → ℤ) (e : ℕ) (i : Fin m) :
    (reducedPower m x e).eval (x i) = x i ^ e := by
  have hroot : Polynomial.eval₂ (RingHom.id ℤ) (x i) (nodePolynomial m x) = 0 := by
    simpa only [Polynomial.eval₂_id] using nodePolynomial_eval m x i
  have h := Polynomial.eval₂_modByMonic_eq_self_of_root
    (p := (X : ℤ[X])^e) hroot
  simpa only [reducedPower, Polynomial.eval₂_id, Polynomial.eval_pow,
    Polynomial.eval_X] using h

/-- Coefficients of all reduced powers, in the orientation required by
Vandermonde matrix multiplication. -/
def powerCoefficients (m : ℕ) (x : Fin m → ℤ) (e : Fin m → ℕ) :
    Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun k j => (reducedPower m x (e j)).coeff k.val

/-- The coefficient matrix gives the power-reduction certificate at every
listed node, with no assumption that distinct labels have distinct nodes.
The empty case is automatic because there is no row index. -/
theorem powerCoefficients_spec (m : ℕ) (x : Fin m → ℤ) (e : Fin m → ℕ)
    (i j : Fin m) :
    x i ^ e j = ∑ k : Fin m, x i ^ k.val * powerCoefficients m x e k j := by
  have hm : 0 < m := by have hi := i.isLt; omega
  have hd := reducedPower_degree m x (e j) hm
  have hsum := Polynomial.eval_eq_sum_range' hd (x i)
  calc
    x i ^ e j = (reducedPower m x (e j)).eval (x i) :=
      (reducedPower_eval m x (e j) i).symm
    _ = ∑ k ∈ Finset.range m, (reducedPower m x (e j)).coeff k * x i ^ k := hsum
    _ = ∑ k ∈ Finset.range m, x i ^ k * (reducedPower m x (e j)).coeff k := by
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = ∑ k : Fin m, x i ^ k.val * powerCoefficients m x e k j := by
      change (∑ k ∈ Finset.range m, x i ^ k * (reducedPower m x (e j)).coeff k) =
        ∑ k : Fin m, x i ^ k.val * (reducedPower m x (e j)).coeff k.val
      symm
      exact Fin.sum_univ_eq_sum_range
        (fun k : ℕ => x i ^ k * (reducedPower m x (e j)).coeff k) m

end
end KTheta.HighMonicCertificate
