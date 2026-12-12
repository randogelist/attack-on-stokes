import OddZeta.Uniform10r3.Spine.FiniteModel
import OddZeta.Uniform10r3.Spine.Annihilator
import OddZeta.Uniform10r3.Spine.Composition

/-! The exact alternative forced by rank defect. A finite functional must
agree on the first D moments and annihilate every Pearson test polynomial. -/
noncomputable section
namespace UniformOddZeta

def FiniteSolution (r t : ℕ) : Prop :=
  ∃ L : Polynomial ℝ →ₗ[ℝ] ℝ,
    (∀ i : ℕ, L (Polynomial.X ^ (2*i)) = 0) ∧
    (∃ P : Polynomial ℝ, P ≠ 0 ∧ ∀ Q : Polynomial ℝ, L (P * Q) = 0) ∧
    (∀ H : Polynomial ℝ, L (pearsonPoly r t H) = 0) ∧
    ∀ i < r + width r, L (Polynomial.X ^ (2*i+1)) = moment r t i

theorem finite_solution_of_model (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (ht : 1 ≤ t)
    (h : FiniteModel r t) : FiniteSolution r t := by
  obtain ⟨s, d, u, hs, hd, hu, he, htest⟩ := h
  obtain ⟨P, hp, hn, ha⟩ := exists_annihilator s u d hd hu
  refine ⟨oddFunctional u, oddFunctional_even u, ⟨P, hp, ha⟩, ?_, ?_⟩
  · let A : Polynomial ℝ :=
      (Polynomial.X + Polynomial.C ((M t : ℝ) + 1)) ^ r *
      (Polynomial.X - Polynomial.C (poleEnd t : ℝ)) ^ cutoff r
    let B : Polynomial ℝ := (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ 2
    refine all_composition_tests (oddFunctional u) P A B hp ha ?_
    intro H hH
    rw [hn] at hH
    have hg : (pearsonPoly r t H).natDegree ≤ 2 * (2 * halfDegree r t) + 2 := by
      have hb := pearsonPoly_degree r t H
      unfold cutoff at hb
      unfold defect at hs
      omega
    have hh := (oddFunctional_eval u (pearsonPoly r t H) (2 * halfDegree r t) hg).trans
      (htest H hH)
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  · intro i hi
    rw [oddFunctional_odd]
    apply he
    have hb : r + width r ≤ 7 * cutoff r - 10 * r := by
      unfold cutoff width
      omega
    have hc : r + width r ≤ halfDegree r t := hb.trans (Nat.le_mul_of_pos_right _ ht)
    omega

theorem rank_of_no_finite_solution (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (ht : 1 ≤ t)
    (h : ¬FiniteSolution r t) : size r t ≤ (hankel r t).rank :=
  rank_of_no_model r t hr h3 ht fun hm => h (finite_solution_of_model r t hr h3 ht hm)

end UniformOddZeta
