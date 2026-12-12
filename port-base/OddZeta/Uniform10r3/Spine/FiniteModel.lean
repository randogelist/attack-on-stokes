import OddZeta.Uniform10r3.Spine.MomentRelation
import OddZeta.Uniform10r3.Spine.Extension

/-! Any deficient square matrix forces a finite recurrence agreeing with
the initial moments and satisfying the first 2s Pearson tests. -/
noncomputable section
namespace UniformOddZeta

def PearsonTests (r t s : ℕ) (u : ℕ → ℝ) : Prop :=
  ∀ H : Polynomial ℝ, H.natDegree < 2 * s →
    ∑ i ∈ Finset.range (2 * halfDegree r t + 1),
      (2 * (pearsonPoly r t H).coeff (2 * i + 1)) * u i = 0

def FiniteModel (r t : ℕ) : Prop :=
  ∃ (s : ℕ) (d u : ℕ → ℝ), s ≤ halfDegree r t - defect r ∧ d s ≠ 0 ∧
    (∀ i, Recurs u d s i) ∧ (∀ j ≤ halfDegree r t + defect r + s, u j = moment r t j) ∧
    PearsonTests r t s u

theorem finite_model_of_defect (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (ht : 1 ≤ t)
    (h : (hankel r t).rank < size r t) : FiniteModel r t := by
  obtain ⟨s, d, u, hs, hd, hu, he⟩ := finite_extension r t hr h3 ht h
  refine ⟨s, d, u, hs, hd, hu, he, ?_⟩
  intro H hH
  obtain ⟨heq, hp⟩ := size_exact r t hr h3 ht
  have hb : H.natDegree + r + width r ≤ halfDegree r t + defect r + s := by
    unfold defect at hs heq ⊢
    omega
  have hh : H.natDegree + r + width r ≤ 2 * halfDegree r t := by omega
  refine Eq.trans ?_ (moment_relation r t hr h3 H hh)
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ≤ halfDegree r t + defect r + s
  · rw [he i hi]
  · have hdeg := pearsonPoly_degree r t H
    unfold cutoff at hdeg
    have hz : (pearsonPoly r t H).coeff (2*i+1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hz, mul_zero, zero_mul, zero_mul]

theorem rank_of_no_model (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (ht : 1 ≤ t)
    (h : ¬FiniteModel r t) : size r t ≤ (hankel r t).rank :=
  le_of_not_gt fun hlt => h (finite_model_of_defect r t hr h3 ht hlt)

end UniformOddZeta
