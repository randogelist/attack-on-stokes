import FrontierArchive.Profile.Dagger.Harmonic

/-!
The density input in this file is an eventual lower bound on actual finite
cardinalities.  Its consequence for normalized harmonic mass is proved here,
not assumed.  The finite Abel inequality below is proved by induction.
-/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace DaggerMazur

/-- Positive lower natural density, expressed without a liminf interface. -/
def PosLowerDensity (F : ℕ → Prop) : Prop := by
  classical
  exact ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    δ * (N : ℝ) ≤ (((Finset.range N).filter F).card : ℝ)

private def countR (F : ℕ → Prop) (N : ℕ) : ℝ := by
  classical
  exact (((Finset.range N).filter F).card : ℝ)

private theorem countR_nonneg (F : ℕ → Prop) (N : ℕ) :
    0 ≤ countR F N := by
  classical
  unfold countR
  positivity

private theorem countR_eq_sum (F : ℕ → Prop) [DecidablePred F] (N : ℕ) :
    countR F N = ∑ k ∈ Finset.range N, if F k then (1 : ℝ) else 0 := by
  classical
  simp [countR]
  congr 1; ext k; simp only [Finset.mem_filter]

private theorem range_sum_shift (f : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), f k) =
      f 0 + ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

/-- An elementary finite Abel inequality.  No sign restriction on the
individual `f k` is necessary; only their prefix sums are bounded below. -/
private theorem weighted_lower_of_prefix_lower
    (f : ℕ → ℝ) (δ C : ℝ)
    (hprefix : ∀ N : ℕ,
      δ * (N : ℝ) - C ≤ ∑ k ∈ Finset.range N, f k) :
    ∀ N : ℕ,
      δ * (∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹) - C ≤
        ∑ k ∈ Finset.range N, f k * ((k : ℝ) + 1)⁻¹ := by
  have hstrong : ∀ N : ℕ,
      δ * (∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹) - C +
          ((∑ k ∈ Finset.range N, f k) - δ * (N : ℝ) + C) /
            ((N : ℝ) + 1) ≤
        ∑ k ∈ Finset.range N, f k * ((k : ℝ) + 1)⁻¹ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        have hD : 0 ≤ (∑ k ∈ Finset.range N, f k) + f N -
            δ * ((N : ℝ) + 1) + C := by
          have hp := hprefix (N + 1)
          simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one] at hp
          linarith
        have hdiv :
            ((∑ k ∈ Finset.range N, f k) + f N -
                δ * ((N : ℝ) + 1) + C) / ((N : ℝ) + 1 + 1) ≤
              ((∑ k ∈ Finset.range N, f k) + f N -
                δ * ((N : ℝ) + 1) + C) / ((N : ℝ) + 1) := by
          apply (div_le_div_iff₀ (by positivity) (by positivity)).2
          nlinarith
        simp only [Finset.sum_range_succ, Nat.cast_succ]
        calc
          δ * ((∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹) +
                ((N : ℝ) + 1)⁻¹) - C +
              ((∑ k ∈ Finset.range N, f k) + f N -
                  δ * ((N : ℝ) + 1) + C) / ((N : ℝ) + 1 + 1)
              = δ * (∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹) - C +
                  δ / ((N : ℝ) + 1) +
                  ((∑ k ∈ Finset.range N, f k) + f N -
                    δ * ((N : ℝ) + 1) + C) / ((N : ℝ) + 1 + 1) := by
                      simp only [div_eq_mul_inv]
                      ring
          _ ≤ δ * (∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹) - C +
                  δ / ((N : ℝ) + 1) +
                  ((∑ k ∈ Finset.range N, f k) + f N -
                    δ * ((N : ℝ) + 1) + C) / ((N : ℝ) + 1) :=
              add_le_add le_rfl hdiv
          _ = δ * (∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹) - C +
                  ((∑ k ∈ Finset.range N, f k) - δ * (N : ℝ) + C) /
                    ((N : ℝ) + 1) + f N * ((N : ℝ) + 1)⁻¹ := by
                      simp only [div_eq_mul_inv]
                      ring
          _ ≤ (∑ k ∈ Finset.range N, f k * ((k : ℝ) + 1)⁻¹) +
                  f N * ((N : ℝ) + 1)⁻¹ := add_le_add ih le_rfl
  intro N
  have hrest : 0 ≤
      ((∑ k ∈ Finset.range N, f k) - δ * (N : ℝ) + C) /
        ((N : ℝ) + 1) := by
    apply div_nonneg
    · have hp := hprefix N
      linarith
    · positivity
  exact (le_add_of_nonneg_right hrest).trans (hstrong N)

/-- Positive lower natural density gives a harmonic lower bound with a fixed
additive error.  The possible membership of zero only changes that error. -/
theorem harmonic_lower_with_constant {F : ℕ → Prop}
    (hF : PosLowerDensity F) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ X : ℕ,
      δ * H X - C ≤ mass F X := by
  classical
  obtain ⟨δ, hδ, N₀, hN₀⟩ := hF
  let C : ℝ := δ * (N₀ : ℝ) + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcount (N : ℕ) : δ * (N : ℝ) - δ * (N₀ : ℝ) ≤ countR F N := by
    by_cases hN : N₀ ≤ N
    · have hl : δ * (N : ℝ) ≤ countR F N := hN₀ N hN
      have hc : 0 ≤ δ * (N₀ : ℝ) := by positivity
      linarith
    · have hNN₀ : (N : ℝ) ≤ (N₀ : ℝ) := by
        exact_mod_cast (show N ≤ N₀ by omega)
      have hm := mul_le_mul_of_nonneg_left hNN₀ (le_of_lt hδ)
      exact (sub_nonpos.mpr hm).trans (countR_nonneg F N)
  let f : ℕ → ℝ := fun k => if F (k + 1) then 1 else 0
  have hprefix (N : ℕ) : δ * (N : ℝ) - C ≤ ∑ k ∈ Finset.range N, f k := by
    have hc := hcount (N + 1)
    rw [countR_eq_sum, range_sum_shift] at hc
    have hz : (if F 0 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    simp only [Nat.cast_add, Nat.cast_one] at hc
    change δ * (N : ℝ) - (δ * (N₀ : ℝ) + 1) ≤
      ∑ k ∈ Finset.range N, if F (k + 1) then (1 : ℝ) else 0
    linarith
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro X
  cases X with
  | zero => simpa [H, mass] using (neg_nonpos.mpr hC)
  | succ N =>
      have hw := weighted_lower_of_prefix_lower f δ C hprefix N
      have hH : H (N + 1) = ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ := by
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

/-- The actual natural-density premise supplies a fixed positive eventual
lower bound for normalized harmonic mass. -/
theorem positive_harmonic_lower {F : ℕ → Prop} (hF : PosLowerDensity F) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℕ in atTop, ε ≤ density F X := by
  obtain ⟨δ, C, hδ, hC, hbound⟩ := harmonic_lower_with_constant hF
  refine ⟨δ / 2, by positivity, ?_⟩
  have he : ∀ᶠ X : ℕ in atTop, 2 * C / δ ≤ H X :=
    H_tendsto_atTop.eventually (eventually_ge_atTop (2 * C / δ))
  filter_upwards [he, eventually_ge_atTop 2] with X hX hX₂
  have hH : 0 < H X := H_pos hX₂
  have hc : 2 * C ≤ δ * H X := by
    have := (div_le_iff₀ hδ).mp hX
    nlinarith
  unfold density
  apply (le_div_iff₀ hH).2
  have hl := hbound X
  nlinarith

end DaggerMazur
