import HLChan.PrimeRoot.Spine.LocalScore
import HLChan.PrimeRoot.Spine.CountBlocks
import HLChan.PrimeRoot.Spine.FamilySize
import HLChan.PrimeRoot.Spine.Glue

/-!
The four ordinary blocks give a weighted average for the normalized score.
Positivity of the four child references suffices. For each fixed block,
translation injects the smaller family into the larger one.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

open MasterPackage.ChallengerDefinitions
open MasterPackage.HardyLittlewood.Composite194
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.PrimeRoot

theorem family_block_mem {k X : ℕ} {D : Finset ℕ} (hD : D ∈ family k X) (i : Fin 4) :
    shift (i.val * X) D ∈ family k (4 * X) := by
  obtain ⟨hp, had⟩ := Finset.mem_filter.mp hD
  obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
  · intro d hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hs he)
    have hi : i.val * X ≤ 3 * X := Nat.mul_le_mul_right X (by omega)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [shift_card, hc]
  · intro p hpk
    rw [occupied_shift (i.val * X) D (Finset.mem_filter.mp hpk).2.pos]
    exact had p hpk

/-- The factor 4 comes from the numerator scale (2t)² = 4t². -/
theorem idealScore_four {k t : ℕ}
    (hpos : ∀ D ∈ family k (4 * t ^ 2), 0 < expectedHits D (t ^ 2))
    {D : Finset ℕ} (hD : D ∈ family k (t ^ 2)) :
    idealScore (2 * t) D =
      4 * ((∑ i : Fin 4, expectedHits (shift (i.val * t ^ 2) D) (t ^ 2) *
          idealScore t (shift (i.val * t ^ 2) D)) /
        (∑ i : Fin 4, expectedHits (shift (i.val * t ^ 2) D) (t ^ 2))) := by
  have hmul : (∑ i : Fin 4, expectedHits (shift (i.val * t ^ 2) D) (t ^ 2) *
        idealScore t (shift (i.val * t ^ 2) D)) =
      (t : ℝ) ^ 2 * ∑ i : Fin 4, (primeTupleCount ⟨shift (i.val * t ^ 2) D⟩ (t ^ 2) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold idealScore
    exact mul_div_cancel₀ _ (hpos _ (family_block_mem hD i)).ne'
  rw [hmul]
  unfold idealScore
  rw [show (2 * t) ^ 2 = 4 * t ^ 2 by ring, primeTupleCount_four, expectedHits_four,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Use the tangent inequality for the square at the weighted mean.
The linear terms cancel, so the estimate has no inverse minimum weight. -/
private theorem mean_square_four (w f : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (a : ℝ) :
    ((∑ i, w i * f i) / (∑ i, w i) - a) ^ 2 ≤ ∑ i, (f i - a) ^ 2 := by
  let m := (∑ i, w i * f i) / (∑ i, w i)
  let S := ∑ i, (f i - a) ^ 2
  have hp : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have hz : (∑ i, w i * (f i - m)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul]
    unfold m
    rw [mul_div_cancel₀ _ hp.ne', sub_self]
  have hsum : (∑ i, w i) * (m - a) ^ 2 + (∑ i, w i * (f i - m)) * (2 * (m - a)) ≤
      (∑ i, w i) * S := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro i _
    have hi : (f i - a) ^ 2 ≤ S :=
      Finset.single_le_sum (f := fun j => (f j - a) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    calc
      _ = w i * ((m - a) ^ 2 + (f i - m) * (2 * (m - a))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by nlinarith only [hi, sq_nonneg (f i - m)]) (hw i).le
  rw [hz, zero_mul, add_zero] at hsum
  exact (mul_le_mul_iff_right₀ hp).mp hsum

private theorem normalized_row {k t : ℕ}
    (hpos : ∀ D ∈ family k (4 * t ^ 2), 0 < expectedHits D (t ^ 2))
    {D : Finset ℕ} (hD : D ∈ family k (t ^ 2)) (a b : ℝ) :
    (b - 4 * a) ^ 2 ≤ 2 * (idealScore (2 * t) D - b) ^ 2 +
      32 * ∑ i : Fin 4, (idealScore t (shift (i.val * t ^ 2) D) - a) ^ 2 := by
  let w (i : Fin 4) := expectedHits (shift (i.val * t ^ 2) D) (t ^ 2)
  let f (i : Fin 4) := idealScore t (shift (i.val * t ^ 2) D)
  let m := (∑ i, w i * f i) / (∑ i, w i)
  have hw (i : Fin 4) : 0 < w i := hpos _ (family_block_mem hD i)
  have hs : (m - a) ^ 2 ≤ ∑ i, (f i - a) ^ 2 := mean_square_four w f hw a
  have he : idealScore (2 * t) D = 4 * m := idealScore_four hpos hD
  rw [he]
  change (b - 4 * a) ^ 2 ≤ 2 * (4 * m - b) ^ 2 + 32 * ∑ i, (f i - a) ^ 2
  nlinarith only [hs, sq_nonneg (b - 8 * m + 4 * a)]

theorem familyMass_block_le (k X : ℕ) (i : Fin 4) (f : Finset ℕ → ℝ) (a : ℝ) :
    (∑ D ∈ family k X, (f (shift (i.val * X) D) - a) ^ 2) ≤
      familyMass k (4 * X) f a := by
  have hsub : (family k X).image (shift (i.val * X)) ⊆ family k (4 * X) := by
    intro E hE
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hE
    exact family_block_mem hD i
  calc
    _ = ∑ D ∈ (family k X).image (shift (i.val * X)), (f D - a) ^ 2 := by
      rw [Finset.sum_image (shift_injective (i.val * X)).injOn]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _

/-- Compare the two centers without assuming a uniform lower bound on
the positive references. Each of the four block images costs one mass. -/
theorem normalized_step (k t : ℕ) (ht : 1 ≤ t)
    (hpos : ∀ D ∈ family k (4 * t ^ 2), 0 < expectedHits D (t ^ 2)) (a b : ℝ) :
    ((family k (t ^ 2)).card : ℝ) * (b - 4 * a) ^ 2 ≤
      2 * familyMass k (t ^ 2) (idealScore (2 * t)) b +
      128 * familyMass k (4 * t ^ 2) (idealScore t) a := by
  have hchildren : (∑ D ∈ family k (t ^ 2),
      ∑ i : Fin 4, (idealScore t (shift (i.val * t ^ 2) D) - a) ^ 2) ≤
      4 * familyMass k (4 * t ^ 2) (idealScore t) a := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _i : Fin 4, familyMass k (4 * t ^ 2) (idealScore t) a :=
        Finset.sum_le_sum fun i _ => familyMass_block_le k (t ^ 2) i (idealScore t) a
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ = ∑ _D ∈ family k (t ^ 2), (b - 4 * a) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ D ∈ family k (t ^ 2), (2 * (idealScore (2 * t) D - b) ^ 2 +
        32 * ∑ i : Fin 4, (idealScore t (shift (i.val * t ^ 2) D) - a) ^ 2) :=
      Finset.sum_le_sum fun _ hD => normalized_row hpos hD a b
    _ = 2 * familyMass k (t ^ 2) (idealScore (2 * t)) b +
        32 * (∑ D ∈ family k (t ^ 2),
          ∑ i : Fin 4, (idealScore t (shift (i.val * t ^ 2) D) - a) ^ 2) := by
      unfold familyMass
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := by linarith only [hchildren]

end MasterPackage.HardyLittlewood.PrimeRoot
