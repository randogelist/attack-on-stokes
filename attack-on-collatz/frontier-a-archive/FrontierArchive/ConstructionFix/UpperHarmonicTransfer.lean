import FrontierArchive.Profile.Dagger.Harmonic

/-!
# Upper count envelopes imply upper harmonic envelopes

This is the upper-bound companion to `Dagger.DensityTransfer`.
It is deliberately finite: a linear prefix-count envelope with one additive
constant yields the same leading coefficient for harmonic mass, again with
one additive constant.  No asymptotic density existence is assumed.
-/

noncomputable section
open scoped BigOperators

namespace DaggerMazur

/-- Count positive indices `1,...,N` by shifting `range N`.  This is the
real-valued indicator sum, hence exactly the corresponding finite cardinality
after coercion.  The sum form is convenient for Abel summation. -/
def positiveCountR (F : ℕ → Prop) (N : ℕ) : ℝ := by
  classical
  exact ∑ k ∈ Finset.range N, if F (k + 1) then (1 : ℝ) else 0

@[simp] theorem positiveCountR_eq_sum (F : ℕ → Prop) [DecidablePred F] (N : ℕ) :
    positiveCountR F N =
      ∑ k ∈ Finset.range N, if F (k + 1) then (1 : ℝ) else 0 := by
  unfold positiveCountR
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : F (k + 1) <;> simp [h]

private theorem range_sum_shift (f : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), f k) =
      f 0 + ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

/-- Finite Abel inequality in the upper direction.  Prefix sums may contain
arbitrary real terms; only the stated prefix upper bound is used. -/
private theorem weighted_upper_of_prefix_upper
    (f : ℕ → ℝ) (δ C : ℝ)
    (hprefix : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, f k) ≤ δ * (N : ℝ) + C) :
    ∀ N : ℕ,
      (∑ k ∈ Finset.range N, f k * ((k : ℝ) + 1)⁻¹) ≤
        δ * (∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹) + C := by
  have hstrong : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, f k * ((k : ℝ) + 1)⁻¹) ≤
        δ * (∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹) + C -
          (δ * (N : ℝ) + C - ∑ k ∈ Finset.range N, f k) /
            ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        have hD : 0 ≤
            δ * ((N : ℝ) + 1) + C -
              ((∑ k ∈ Finset.range N, f k) + f N) := by
          have hp := hprefix (N + 1)
          simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one] at hp
          exact sub_nonneg.mpr hp
        have hdiv :
            (δ * ((N : ℝ) + 1) + C -
                ((∑ k ∈ Finset.range N, f k) + f N)) /
                  ((N : ℝ) + 1 + 1) ≤
              (δ * ((N : ℝ) + 1) + C -
                ((∑ k ∈ Finset.range N, f k) + f N)) /
                  ((N : ℝ) + 1) := by
          apply (div_le_div_iff₀ (by positivity) (by positivity)).2
          nlinarith
        simp only [Finset.sum_range_succ, Nat.cast_succ]
        calc
          (∑ k ∈ Finset.range N, f k * ((k : ℝ) + 1)⁻¹) +
                f N * ((N : ℝ) + 1)⁻¹
              ≤ (δ * (∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹) + C -
                    (δ * (N : ℝ) + C - ∑ k ∈ Finset.range N, f k) /
                      ((N : ℝ) + 1)) +
                    f N * ((N : ℝ) + 1)⁻¹ := by
                exact add_le_add ih le_rfl
          _ = δ * ((∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹) +
                    ((N : ℝ) + 1)⁻¹) + C -
                (δ * ((N : ℝ) + 1) + C -
                  ((∑ k ∈ Finset.range N, f k) + f N)) /
                    ((N : ℝ) + 1) := by
                      simp only [div_eq_mul_inv]
                      ring
          _ ≤ δ * ((∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹) +
                    ((N : ℝ) + 1)⁻¹) + C -
                (δ * ((N : ℝ) + 1) + C -
                  ((∑ k ∈ Finset.range N, f k) + f N)) /
                    ((N : ℝ) + 1 + 1) := by
                      linarith
  intro N
  have hrest : 0 ≤
      (δ * (N : ℝ) + C - ∑ k ∈ Finset.range N, f k) /
        ((N : ℝ) + 1) := by
    apply div_nonneg
    · exact sub_nonneg.mpr (hprefix N)
    · positivity
  exact (hstrong N).trans (sub_le_self _ hrest)

/-- A uniform affine upper envelope for positive prefix counts. -/
def PositiveCountUpperEnvelope (F : ℕ → Prop) (δ C : ℝ) : Prop :=
  ∀ N : ℕ, positiveCountR F N ≤ δ * (N : ℝ) + C

/-- Finite count-to-harmonic transfer.  The leading coefficient is unchanged. -/
theorem harmonic_upper_of_positive_count
    {F : ℕ → Prop} {δ C : ℝ}
    (hCount : PositiveCountUpperEnvelope F δ C) :
    ∀ X : ℕ, mass F X ≤ δ * H X + C := by
  classical
  have hC : 0 ≤ C := by
    have h0 := hCount 0
    simpa [positiveCountR] using h0
  intro X
  cases X with
  | zero =>
      simpa [mass, H] using hC
  | succ N =>
      let f : ℕ → ℝ := fun k => if F (k + 1) then 1 else 0
      have hprefix : ∀ M : ℕ,
          (∑ k ∈ Finset.range M, f k) ≤ δ * (M : ℝ) + C := by
        intro M
        have hc := hCount M
        rw [positiveCountR_eq_sum] at hc
        simpa [f] using hc
      have hw := weighted_upper_of_prefix_upper f δ C hprefix N
      have hH : H (N + 1) =
          ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ := by
        unfold H
        rw [range_sum_shift]
        simp only [Nat.cast_zero, inv_zero, zero_add, Nat.cast_add, Nat.cast_one]
      have hm : mass F (N + 1) =
          ∑ k ∈ Finset.range N, f k * ((k : ℝ) + 1)⁻¹ := by
        unfold mass
        rw [range_sum_shift]
        simp only [Nat.cast_zero, inv_zero, ite_self, zero_add]
        apply Finset.sum_congr rfl
        intro k hk
        by_cases h : F (k + 1) <;>
          simp [f, h, Nat.cast_add, Nat.cast_one]
      simpa only [Nat.succ_eq_add_one, hH, hm] using hw

/-- Harmonic mass is subadditive under union. -/
theorem mass_union_le (F G : ℕ → Prop) (X : ℕ) :
    mass (fun n => F n ∨ G n) X ≤ mass F X + mass G X := by
  classical
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n hn
  by_cases hF : F n <;> by_cases hG : G n <;> simp [hF, hG]

/-- A fixed finite exceptional prefix has harmonic mass bounded by the fixed
harmonic constant `H E`, independently of the later cutoff `X`. -/
private theorem H_mono {X Y : ℕ} (hXY : X ≤ Y) :
    H X ≤ H Y := by
  unfold H
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hXY)
  intro n _hnY _hnX
  exact inv_nonneg.mpr (Nat.cast_nonneg n)

theorem mass_lt_cutoff_le_H (E X : ℕ) :
    mass (fun n => n < E) X ≤ H E := by
  by_cases hXE : X ≤ E
  · exact (mass_le_H (fun n => n < E) X).trans (H_mono hXE)
  · have hEX : E ≤ X := by omega
    have heq : mass (fun n => n < E) E = mass (fun n => n < E) X := by
      apply mass_gap_eq hEX
      intro n hnE _hnX hn
      exact (not_lt_of_ge hnE) hn
    rw [← heq]
    exact mass_le_H (fun n => n < E) E

end DaggerMazur
