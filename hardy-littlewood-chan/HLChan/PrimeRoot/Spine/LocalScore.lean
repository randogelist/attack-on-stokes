import HLChan.PrimeRoot.Spine.ChainLoss
import HLChan.PrimeRoot.Spine.CountBlocks
import HLChan.PrimeRoot.Spine.TranslateRoster

/-!
Comparison between an integer score on a roster representative and the
unrounded score of each translated copy. The two boundary estimates use
the same decomposition of [1, x + i] at x and at i. Only the two end
intervals of length i survive subtraction.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open MasterPackage.ChallengerDefinitions
open MasterPackage.HardyLittlewood.Composite194
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.PrimeRoot

def idealScore (t : ℕ) (D : Finset ℕ) : ℝ :=
  (t : ℝ) ^ 2 * (primeTupleCount ⟨D⟩ (t ^ 2) : ℝ) / expectedHits D (t ^ 2)

theorem tuple_count_le_length (D : Finset ℕ) (x : ℕ) :
    (primeTupleCount ⟨D⟩ x : ℝ) ≤ (x : ℝ) := by
  have h : primeTupleCount ⟨D⟩ x ≤ x := by
    unfold primeTupleCount
    refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
    simp [Nat.card_Icc]
  exact_mod_cast h

theorem count_shift_boundary (D : Finset ℕ) (x i : ℕ) :
    |(primeTupleCount ⟨D⟩ x : ℝ) - (primeTupleCount ⟨shift i D⟩ x : ℝ)| ≤ (i : ℝ) := by
  have h := primeTupleCount_add D x i
  rw [Nat.add_comm x i, primeTupleCount_add D i x] at h
  have hl : (0 : ℝ) ≤ (primeTupleCount ⟨D⟩ i : ℝ) := Nat.cast_nonneg _
  have hr : (0 : ℝ) ≤ (primeTupleCount ⟨shift x D⟩ i : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith only [h, hl, hr, tuple_count_le_length D i,
    tuple_count_le_length (shift x D) i]

theorem density_shift_boundary {D : Finset ℕ} (hD : ∀ d ∈ D, 1 ≤ d) (x i : ℕ) :
    |densitySum D x - densitySum (shift i D) x| ≤ (i : ℝ) * 2 ^ D.card := by
  have hs : ∀ d ∈ shift x D, 1 ≤ d := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    exact (hD e he).trans (Nat.le_add_left _ _)
  obtain ⟨hl, hu⟩ := densitySum_bounds hD i
  obtain ⟨hl', hu'⟩ := densitySum_bounds hs i
  rw [shift_card] at hu'
  have h := densitySum_add D x i
  rw [Nat.add_comm x i, densitySum_add D i x] at h
  rw [abs_le]
  constructor <;> linarith only [h, hl, hu, hl', hu']

theorem expectedHits_shift_boundary {D : Finset ℕ} (hD : ∀ d ∈ D, 1 ≤ d) (x i : ℕ) :
    |expectedHits D x - expectedHits (shift i D) x| ≤
      |(ShiftPattern.mk D).singularSeries| * ((i : ℝ) * 2 ^ D.card) := by
  unfold expectedHits
  rw [singularSeries_shift, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (density_shift_boundary hD x i) (abs_nonneg _)

/-- The chain exclusions and the count boundary, uniform over i < t. -/
def localCountLoss (k t : ℕ) : ℝ :=
  (t : ℝ) * (3 + 3 * (k : ℝ) ^ 2 + 2 * (k : ℝ) *
    (Real.log (20 * (t : ℝ) ^ 2) / Real.log 2)) + (t : ℝ)

/-- The rounding, quadrature and Euler errors, followed by the density boundary. -/
def localReferenceLoss (k t : ℕ) (D : Finset ℕ) : ℝ :=
  1 + (t : ℝ) * 2 ^ k +
  tickEuler k t D * ((t : ℝ) * 2 ^ k * (1 + (k : ℝ) * (3 + 2 * Real.log (t : ℝ)))) +
  |tickEuler k t D - (ShiftPattern.mk D).singularSeries| * ((t : ℝ) ^ 2 * 2 ^ k) +
  |(ShiftPattern.mk D).singularSeries| * ((t : ℝ) * 2 ^ k)

/-- A bound independent of the translation offset and of prime tuple counts. -/
def localBound (k t : ℕ) (D : Finset ℕ) (B : ℝ) : ℝ :=
  1 + (t : ℝ) ^ 2 * localCountLoss k t / B +
    (t : ℝ) ^ 2 * (t : ℝ) ^ 2 * localReferenceLoss k t D / B ^ 2

private theorem local_triangle (a b c : ℝ) : |a - c| ≤ |a - b| + |b - c| := by
  rw [show a - c = (a - b) + (b - c) by ring]
  exact abs_add_le _ _

theorem reference_gap {k t i : ℕ} {D : Finset ℕ} (ht : 1 ≤ t)
    (hd : ∀ d ∈ D, 1 ≤ d) (hk : D.card = k) (hi : i < t) :
    |(referenceCount k t D : ℝ) - expectedHits (shift i D) (t ^ 2)| ≤
      localReferenceLoss k t D := by
  have hb := expectedHits_shift_boundary hd (t ^ 2) i
  have hi' : (i : ℝ) ≤ (t : ℝ) := by exact_mod_cast hi.le
  rw [hk] at hb
  unfold localReferenceLoss
  refine (local_triangle _ (expectedHits D (t ^ 2)) _).trans (add_le_add ?_ ?_)
  · exact referenceCount_error ht hd hk (ShiftPattern.mk D).singularSeries
  · exact hb.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hi' (by positivity)) (abs_nonneg _))

/-- Only the representative is trimmed. The shifted count has no width restriction. -/
theorem score_shift_error {k t i : ℕ} {D : Finset ℕ} (ht : 1 ≤ t)
    (hD : D ⊆ Finset.Icc 1 (8 * t ^ 2)) (hk : D.card = k) (hi : i < t)
    {B : ℝ} (hB : 0 < B) (hr : B ≤ (referenceCount k t D : ℝ))
    (hf : B ≤ expectedHits (shift i D) (t ^ 2)) :
    |(score k t D : ℝ) - idealScore t (shift i D)| ≤ localBound k t D B := by
  have hp : ∀ d ∈ D, 1 ≤ d := fun _ hd => (Finset.mem_Icc.mp (hD hd)).1
  have hit : (i : ℝ) ≤ (t : ℝ) := by exact_mod_cast hi.le
  let N := (primeTupleCount ⟨shift i D⟩ (t ^ 2) : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hN' : N ≤ (t : ℝ) ^ 2 := by
    have hu := tuple_count_le_length (shift i D) (t ^ 2)
    rw [Nat.cast_pow] at hu
    exact hu
  have hnum : |(trimmedCount t D : ℝ) - N| ≤ localCountLoss k t := by
    unfold localCountLoss
    refine (local_triangle _ (primeTupleCount ⟨D⟩ (t ^ 2) : ℝ) _).trans (add_le_add ?_ ?_)
    · rw [abs_sub_comm]
      exact chain_loss_real ht hD hk
    · exact (count_shift_boundary D (t ^ 2) i).trans hit
  have hden : |(referenceCount k t D : ℝ) - expectedHits (shift i D) (t ^ 2)| ≤
      localReferenceLoss k t D := by
    exact reference_gap ht hp hk hi
  unfold idealScore localBound
  refine (score_error k t D hN hB hr hf).trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (sq_nonneg _)) hB.le
  · exact div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hN' (sq_nonneg _)) hden
        (abs_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _)

end MasterPackage.HardyLittlewood.PrimeRoot
