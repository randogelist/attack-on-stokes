import PreLean.Spine.Admission.PAHVRBR
import PreLean.Spine.Admission.PAHVRProductSupport
import PreLean.Spine.Admission.PAHVRProductFinite

/-!
# What multiplication by a nonvanishing polynomial preserves

The two finite inequalities need only agree eventually. At the exact
base point, a relation and its product have the same vanishing pattern
of gradient entries and prime-power coefficients.
-/

namespace Secondgen.Admission

open Filter
open scoped Topology

theorem relation_mul_iff_of_eval_ne (A p : Poly) (hA : evalP A ≠ 0) :
    Relation (A * p) ↔ Relation p := by
  rw [relation_iff_eval_eq_zero, relation_iff_eval_eq_zero, map_mul, mul_eq_zero, or_iff_right hA]

private theorem gradient_zero_all_iff (p : Poly) :
    (∀ i ∈ p.vars, gradient p i = 0) ↔ ∀ i, gradient p i = 0 := by
  refine ⟨?_, fun h i _ => h i⟩
  intro h i
  by_cases hi : i ∈ p.vars
  · exact h i hi
  · rw [gradient, MvPolynomial.pderiv_eq_zero_of_notMem_vars hi, map_zero]

theorem gradient_mul_zero_iff (A p : Poly) (hA : evalP A ≠ 0) (hp : Relation p) :
    (∀ i ∈ (A * p).vars, gradient (A * p) i = 0) ↔
      ∀ i ∈ p.vars, gradient p i = 0 := by
  rw [gradient_zero_all_iff, gradient_zero_all_iff]
  apply forall_congr'
  intro i
  rw [gradient_mul_of_relation A p hp, mul_eq_zero, or_iff_right hA]

theorem ahvrBinomial_mul_subexponential_iff (A p : Poly) (hA : evalP A ≠ 0)
    (hp : Relation p) :
    HasSubexponentialGrowth (fun N => ‖ahvrBinomial (A * p).vars (A * p) N‖) ↔
      HasSubexponentialGrowth (fun N => ‖ahvrBinomial p.vars p N‖) := by
  rw [ahvrBinomial_subexponential_iff, ahvrBinomial_subexponential_iff]
  exact gradient_mul_zero_iff A p hA hp

/-- At sufficiently late stages the test agrees with a fixed statement
about the gradient. This applies to every polynomial, including zero. -/
theorem ahvrBinomialTest_eventually_iff (p : Poly) :
    ∀ᶠ N in atTop, (AHVRBinomialTest ahvrExplicitInput p N ↔
      (Relation p → ∀ i ∈ p.vars, gradient p i = 0)) := by
  by_cases hp : Relation p
  · by_cases hg : ∀ i ∈ p.vars, gradient p i = 0
    · filter_upwards [ahvrBinomialTest_of_zero_gradient ahvrExplicitInput_accuracy p hg] with N hN
      exact iff_of_true hN (fun _ => hg)
    · have hne : ∃ i ∈ p.vars, gradient p i ≠ 0 := by
        by_contra! h
        exact hg h
      filter_upwards [ahvrBinomialTest_fails ahvrExplicitInput_accuracy p hp hne] with N hN
      exact iff_of_false hN (fun h => hg (h hp))
  · filter_upwards [ahvrBinomialTest_of_nonrelation ahvrExplicitInput_accuracy p hp] with N hN
    exact iff_of_true hN (fun h => (hp h).elim)

/-- The polynomial may be arbitrary. The multiplier must be nonzero at Z. -/
theorem ahvrBinomialTest_mul_eventually (A p : Poly) (hA : evalP A ≠ 0) :
    ∀ᶠ N in atTop, (AHVRBinomialTest ahvrExplicitInput (A * p) N ↔
      AHVRBinomialTest ahvrExplicitInput p N) := by
  filter_upwards [ahvrBinomialTest_eventually_iff (A * p), ahvrBinomialTest_eventually_iff p]
    with N hl hr
  rw [hl, hr, relation_mul_iff_of_eval_ne A p hA]
  exact forall_congr' fun hp => gradient_mul_zero_iff A p hA hp

theorem ahvrFiniteBinomial_eq_vars (Y : ℕ → Index → ℂ) (I : Finset Index)
    (p : Poly) (hI : p.vars ⊆ I) (N : ℕ) :
    ahvrFiniteBinomial Y I p N = ahvrFiniteBinomial Y p.vars p N := by
  unfold ahvrFiniteBinomial
  symm
  apply Finset.sum_subset hI
  intro i _ hi
  rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hi, map_zero, zero_mul]

/-- At finite inputs the second term is essential, even for an exact relation. -/
theorem ahvrFiniteBinomial_mul_vars (Y : ℕ → Index → ℂ) (A p : Poly) (N : ℕ) :
    ahvrFiniteBinomial Y (A * p).vars (A * p) N =
      MvPolynomial.aeval (Y N) A * ahvrFiniteBinomial Y p.vars p N +
      MvPolynomial.aeval (Y N) p * ahvrFiniteBinomial Y A.vars A N := by
  let I := (A * p).vars ∪ (p.vars ∪ A.vars)
  have h₁ : (A * p).vars ⊆ I := Finset.subset_union_left
  have h₂ : p.vars ⊆ I := Finset.subset_union_left.trans Finset.subset_union_right
  have h₃ : A.vars ⊆ I := Finset.subset_union_right.trans Finset.subset_union_right
  rw [← ahvrFiniteBinomial_eq_vars Y I _ h₁, ← ahvrFiniteBinomial_eq_vars Y I _ h₂,
    ← ahvrFiniteBinomial_eq_vars Y I _ h₃]
  exact ahvrFiniteBinomial_mul Y I A p N

theorem ahvrFiniteBinomial_mul_limit_vars (A p : Poly) (hp : Relation p) :
    Tendsto (fun N => ahvrFiniteBinomial ahvrExplicitInput (A * p).vars (A * p) N -
      evalP A * ahvrFiniteBinomial ahvrExplicitInput p.vars p N) atTop (𝓝 0) := by
  let I := (A * p).vars ∪ p.vars
  have h₁ : (A * p).vars ⊆ I := Finset.subset_union_left
  have h₂ : p.vars ⊆ I := Finset.subset_union_right
  refine (ahvrFiniteBinomial_mul_limit I A p hp).congr' ?_
  filter_upwards with N
  rw [ahvrFiniteBinomial_eq_vars _ I _ h₁, ahvrFiniteBinomial_eq_vars _ I _ h₂]

/-- The finite responses recover the exact factor on every transverse relation. -/
theorem ahvrFiniteBinomial_mul_ratio_vars (A p : Poly) (hp : Relation p)
    (hg : ∃ i ∈ p.vars, gradient p i ≠ 0) :
    Tendsto (fun N => ahvrFiniteBinomial ahvrExplicitInput (A * p).vars (A * p) N /
      ahvrFiniteBinomial ahvrExplicitInput p.vars p N) atTop (𝓝 (evalP A)) := by
  let I := (A * p).vars ∪ p.vars
  have h₁ : (A * p).vars ⊆ I := Finset.subset_union_left
  have h₂ : p.vars ⊆ I := Finset.subset_union_right
  obtain ⟨i, hi, hne⟩ := hg
  refine (ahvrFiniteBinomial_mul_ratio I A p hp ⟨i, h₂ hi, hne⟩).congr' ?_
  filter_upwards with N
  rw [ahvrFiniteBinomial_eq_vars _ I _ h₁, ahvrFiniteBinomial_eq_vars _ I _ h₂]

end Secondgen.Admission
