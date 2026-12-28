import AdaptiveWeights

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

noncomputable section
namespace AdaptiveEndpoint
open scoped BigOperators
attribute [local instance] Classical.propDecidable

private theorem W_double_le_harmonic (X : ℕ) :
    W (2 * X) ≤ ConditionalClosure.harmonic X := by
  have h := WeightDyadic.oddPrefix_eq rawWeight (2 * X)
  rw [WeightDyadic.oddPrefix_rawWeight] at h
  have he : (2 * X + 1) / 2 = X := by omega
  rw [he] at h
  rw [h, ConditionalClosure.NaturalLogBridge.harmonic_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  unfold rawWeight
  apply inv_anti₀ (by positivity)
  push_cast
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  linarith

private theorem harmonic_one_le {X : ℕ} (hX : 0 < X) :
    1 ≤ ConditionalClosure.harmonic X := by
  have h := harmonic_mono (show 1 ≤ X by omega)
  norm_num [ConditionalClosure.harmonic] at h ⊢
  exact h

private theorem harmonic_double_le_twice {X : ℕ} (hX : 0 < X) :
    ConditionalClosure.harmonic (2 * X) ≤ 2 * ConditionalClosure.harmonic X := by
  have h := harmonic_half_gap_le_one (2 * X)
  have hh := harmonic_one_le hX
  have he : 2 * X / 2 = X := by omega
  rw [he] at h
  linarith

private theorem syracuse_le_twice {X u : ℕ} (hu : u ∈ starts X) :
    syracuse u ≤ 2 * X := by
  obtain ⟨huX, hup, huo⟩ := mem_starts.mp hu
  have hv := valuation_pos huo
  have hp : 2 ≤ (2 : ℕ) ^ valuation u :=
    by
      have h := Nat.pow_le_pow_right (by norm_num : 1 ≤ (2 : ℕ)) hv
      simpa using h
  have hf := syracuse_factorization u
  have hm := Nat.mul_le_mul_right (syracuse u) hp
  nlinarith

private theorem rawWeight_valuation_bound {u : ℕ} (hu : 0 < u) :
    rawWeight u ≤ 4 / (2 : ℝ) ^ valuation u * rawWeight (syracuse u) := by
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hsR : (0 : ℝ) < syracuse u := by exact_mod_cast syracuse_pos u
  have hpR : (0 : ℝ) < (2 : ℝ) ^ valuation u := by positivity
  have hf : (2 : ℝ) ^ valuation u * (syracuse u : ℝ) = 3 * (u : ℝ) + 1 := by
    exact_mod_cast syracuse_factorization u
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  unfold rawWeight
  field_simp
  nlinarith

private theorem valuation_fiber_bound (X r : ℕ) :
    (∑ u ∈ (starts X).filter (fun u => valuation u = r), rawWeight u) ≤
      (4 / (2 : ℝ) ^ r) * W (2 * X) := by
  let s := (starts X).filter (fun u => valuation u = r)
  have hinj : Set.InjOn syracuse ↑s := by
    intro u hu v hv heq
    have hur := (Finset.mem_filter.mp hu).2
    have hvr := (Finset.mem_filter.mp hv).2
    have hfu := syracuse_factorization u
    have hfv := syracuse_factorization v
    rw [hur] at hfu
    rw [hvr, ← heq] at hfv
    omega
  have hsubset : s.image syracuse ⊆ starts (2 * X) := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    exact mem_starts.mpr ⟨syracuse_le_twice (Finset.mem_filter.mp hu).1,
      syracuse_pos u, syracuse_odd u⟩
  have him : (∑ u ∈ s, rawWeight (syracuse u)) ≤
      W (2 * X) := by
    rw [← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun u _ _ => rawWeight_nonneg u)
  calc
    _ ≤ ∑ u ∈ s, (4 / (2 : ℝ) ^ r) * rawWeight (syracuse u) := by
      apply Finset.sum_le_sum
      intro u hu
      have hmu := (Finset.mem_filter.mp hu).1
      have hr := (Finset.mem_filter.mp hu).2
      simpa only [hr] using rawWeight_valuation_bound (mem_starts.mp hmu).2.1
    _ = (4 / (2 : ℝ) ^ r) * ∑ u ∈ s, rawWeight (syracuse u) := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left him (by positivity)

private theorem square_geometric_sum_identity (R : ℕ) :
    (∑ r ∈ Finset.range R, (r : ℝ)^2 / (2 : ℝ)^r) +
      (2 * (R : ℝ)^2 + 4 * (R : ℝ) + 6) / (2 : ℝ)^R = 6 := by
  induction R with
  | zero => norm_num
  | succ R ih =>
    rw [Finset.sum_range_succ]
    push_cast
    rw [show (2 : ℝ) ^ (R + 1) = (2 : ℝ) ^ R * 2 by rw [pow_succ]]
    have hp : (2 : ℝ)^R ≠ 0 := by positivity
    field_simp at ih ⊢
    nlinarith

private theorem square_geometric_sum_le (R : ℕ) :
    (∑ r ∈ Finset.range R, (r : ℝ)^2 / (2 : ℝ)^r) ≤ 6 := by
  have h := square_geometric_sum_identity R
  have hp : 0 ≤ (2 * (R : ℝ)^2 + 4 * (R : ℝ) + 6) / (2 : ℝ)^R := by positivity
  linarith

/-- A uniform second moment for the actual initial Syracuse valuation.
The estimate uses only its exact factorization and finite harmonic sums. -/
theorem initial_second_moment_le_48 (X : ℕ) :
    (∑ u ∈ starts X, rawWeight u * (valuation u : ℝ)^2) ≤ 48 * W X := by
  by_cases hX : X = 0
  · subst X
    simp [starts, W]
  have hXp : 0 < X := by omega
  let R := (starts X).sup valuation + 1
  have hR : ∀ u ∈ starts X, valuation u < R := by
    intro u hu
    exact Nat.lt_succ_of_le (Finset.le_sup hu)
  have hsplit :
      (∑ u ∈ starts X, rawWeight u * (valuation u : ℝ)^2) =
      ∑ r ∈ Finset.range R, (r : ℝ)^2 *
        ∑ u ∈ (starts X).filter (fun u => valuation u = r), rawWeight u := by
    simp only [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.sum_eq_single (valuation u)]
    · simp [mul_comm]
    · intro b hb hbu
      simp [Ne.symm hbu]
    · intro hv
      exact False.elim (hv (Finset.mem_range.mpr (hR u hu)))
  rw [hsplit]
  calc
    _ ≤ ∑ r ∈ Finset.range R, (r : ℝ)^2 *
        ((4 / (2 : ℝ)^r) * W (2 * X)) := by
      apply Finset.sum_le_sum
      intro r _
      exact mul_le_mul_of_nonneg_left (valuation_fiber_bound X r) (sq_nonneg _)
    _ = 4 * W (2 * X) *
        (∑ r ∈ Finset.range R, (r : ℝ)^2 / (2 : ℝ)^r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ ≤ 4 * W (2 * X) * 6 :=
      mul_le_mul_of_nonneg_left (square_geometric_sum_le R)
        (mul_nonneg (by norm_num) (W_nonneg _))
    _ ≤ 48 * W X := by
      have h1 := W_double_le_harmonic X
      have h2 := harmonic_le_twice_W X
      linarith

theorem initial_second_moment_le (X : ℕ) :
    (∑ u ∈ starts X, rawWeight u * (valuation u : ℝ)^2) ≤ 96 * W X := by
  have h := initial_second_moment_le_48 X
  have hw := W_nonneg X
  linarith

end AdaptiveEndpoint
