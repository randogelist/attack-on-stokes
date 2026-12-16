import CX_01_OZDI.main
noncomputable section
namespace CX01OZDI
-- R49: genuine least-total-degree sector, not a redefinition of frozen CX.
def RRMinimal (p : Poly) : Prop :=
  p ≠ 0 ∧ Relation p ∧ ∀ q : Poly, q ≠ 0 → Relation q → p.totalDegree ≤ q.totalDegree

theorem rr_minimal_gradient (p : Poly) (hp : RRMinimal p) :
    ∃ i, gradient p i ≠ 0 := by
  obtain ⟨i, hi, hd⟩ := polynomial_descent_of_partial_facts
    (constant_of_partial_coefficients partial_coefficient_derived)
    strict_partial_degree_derived p hp.1 hp.2.1
  refine ⟨i, ?_⟩
  intro hz
  have h := hp.2.2 (MvPolynomial.pderiv i p) hi hz
  omega

theorem rr_minimal_exists (h : ¬ OZDI.Statement) : ∃ p, RRMinimal p := by
  classical
  obtain ⟨p, hp, hr, _⟩ := minimal_relation_of_descent
    (polynomial_descent_of_partial_facts
      (constant_of_partial_coefficients partial_coefficient_derived)
      strict_partial_degree_derived) h
  let Q : ℕ → Prop := fun n => ∃ q : Poly, q ≠ 0 ∧ Relation q ∧ q.totalDegree = n
  have hQ : ∃ n, Q n := ⟨p.totalDegree, p, hp, hr, rfl⟩
  obtain ⟨q, hq, hqr, hd⟩ := Nat.find_spec hQ
  refine ⟨q, hq, hqr, ?_⟩
  intro r hne hrel
  rw [hd]
  exact Nat.find_min' hQ ⟨r, hne, hrel, rfl⟩
end CX01OZDI
