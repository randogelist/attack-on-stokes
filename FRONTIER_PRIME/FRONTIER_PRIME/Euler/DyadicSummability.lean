import FRONTIER_PRIME.Expanded

/-! A dyadic counting bound gives absolute summability of the reciprocal
squares. The estimates concern arbitrary finite sets of indices and thus
retain multiplicity when several indices represent the same point. -/

namespace FrontierPrime.Expanded
set_option autoImplicit false

theorem inv_sq_from_counts {ι : Type} (ρ : ι → ℂ)
    (hsmall : Set.Finite {i | ‖ρ i‖ ≤ 1}) (A : ℝ) (ha : 0 ≤ A)
    (hcount : ∀ n : ℕ, ∀ S : Finset ι,
      (∀ i ∈ S, ‖ρ i‖ ≤ (2 : ℝ) ^ (n + 1)) →
      (S.card : ℝ) ≤ A * (n + 1 : ℝ) * (2 : ℝ) ^ n) :
    Summable (fun i => (‖ρ i‖⁻¹) ^ 2) := by
  classical
  let w : ι → ℝ := fun i => (‖ρ i‖⁻¹) ^ 2
  let C := ∑ i ∈ hsmall.toFinset, w i
  have hw : 0 ≤ w := fun i => sq_nonneg _
  -- R n bounds all shells from radius 2^n onwards.
  let R : ℕ → ℝ := fun n => A * (2 * (n : ℝ) + 4) / (2 : ℝ) ^ n
  have hR (n : ℕ) :
      A * ((n : ℝ) + 1) / (2 : ℝ) ^ n + R (n + 1) = R n := by
    dsimp only [R]
    rw [Nat.cast_succ, pow_succ]
    field_simp <;> ring
  have hbound (n : ℕ) : ∀ S : Finset ι, (∀ i ∈ S, ‖ρ i‖ ≤ (2 : ℝ) ^ n) →
      (∑ i ∈ S, w i) + R n ≤ C + R 0 := by
    induction n with
    | zero =>
      intro S hS
      have hsub : S ⊆ hsmall.toFinset := by
        intro i hi
        apply hsmall.mem_toFinset.mpr
        exact (hS i hi).trans_eq (pow_zero _)
      exact add_le_add (Finset.sum_mono_set_of_nonneg hw hsub) le_rfl
    | succ n ih =>
      intro S hS
      let T := S.filter (fun i => ‖ρ i‖ ≤ (2 : ℝ) ^ n)
      let U := S.filter (fun i => ¬ ‖ρ i‖ ≤ (2 : ℝ) ^ n)
      have hT := ih T (fun i hi => (Finset.mem_filter.mp hi).2)
      have hcard := hcount n U (fun i hi => hS i (Finset.mem_filter.mp hi).1)
      have hU : (∑ i ∈ U, w i) ≤ A * ((n : ℝ) + 1) / (2 : ℝ) ^ n := by
        calc
          _ ≤ ∑ _i ∈ U, (((2 : ℝ) ^ n)⁻¹) ^ 2 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : (2 : ℝ) ^ n < ‖ρ i‖ := lt_of_not_ge (Finset.mem_filter.mp hi).2
            exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _))
              (inv_anti₀ (by positivity) hi'.le) 2
          _ = (U.card : ℝ) * (((2 : ℝ) ^ n)⁻¹) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ A * ((n : ℝ) + 1) * (2 : ℝ) ^ n * (((2 : ℝ) ^ n)⁻¹) ^ 2 :=
            mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
          _ = _ := by field_simp <;> ring
      have hsplit : (∑ i ∈ T, w i) + (∑ i ∈ U, w i) = ∑ i ∈ S, w i :=
        Finset.sum_filter_add_sum_filter_not S (fun i => ‖ρ i‖ ≤ (2 : ℝ) ^ n) w
      rw [← hsplit, add_assoc]
      exact (add_le_add le_rfl ((add_le_add hU le_rfl).trans_eq (hR n))).trans hT
  refine summable_of_sum_le (f := w) (c := C + R 0) hw ?_
  intro S
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (∑ i ∈ S, ‖ρ i‖) (by norm_num : (1 : ℝ) < 2)
  have hS (i : ι) (hi : i ∈ S) : ‖ρ i‖ ≤ (2 : ℝ) ^ n :=
    (Finset.single_le_sum (f := fun j => ‖ρ j‖) (fun _ _ => norm_nonneg _) hi).trans hn.le
  have hr : 0 ≤ R n := by
    dsimp only [R]
    positivity
  exact (le_add_of_nonneg_right hr).trans (hbound n S hS)

end FrontierPrime.Expanded
