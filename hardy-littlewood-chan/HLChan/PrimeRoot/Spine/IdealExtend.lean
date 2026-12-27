import HLChan.PrimeRoot.Spine.FamilySize
import HLChan.PrimeRoot.Spine.LocalScore
import HLChan.PrimeRoot.Spine.CountBlocks
import HLChan.PrimeRoot.Spine.Glue

/-!
Recover a prefix of length X from the prefix of length 49 X and the three
following intervals of length 16 X. Translation preserves the singular series,
so dividing the count by that series before subtracting the density gives an
additive error. The only cancellation needed is of a positive density sum.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

open MasterPackage.ChallengerDefinitions
open MasterPackage.HardyLittlewood.Composite194
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.PrimeRoot

private def adjusted (D : Finset ℕ) (x : ℕ) : ℝ :=
  (primeTupleCount ⟨D⟩ x : ℝ) / (ShiftPattern.mk D).singularSeries - densitySum D x

private theorem adjusted_add (D : Finset ℕ) (x y : ℕ) :
    adjusted D (x + y) = adjusted D x + adjusted (shift x D) y := by
  unfold adjusted
  rw [primeTupleCount_add, densitySum_add, singularSeries_shift, add_div]
  ring

private theorem adjusted_prefix (D : Finset ℕ) (t : ℕ) :
    adjusted D (t ^ 2) = adjusted D ((7 * t) ^ 2) -
      adjusted (shift (33 * t ^ 2) D) ((4 * t) ^ 2) -
      adjusted (shift (17 * t ^ 2) D) ((4 * t) ^ 2) -
      adjusted (shift (t ^ 2) D) ((4 * t) ^ 2) := by
  have h₁ := adjusted_add D (t ^ 2) ((4 * t) ^ 2)
  have h₂ := adjusted_add D (17 * t ^ 2) ((4 * t) ^ 2)
  have h₃ := adjusted_add D (33 * t ^ 2) ((4 * t) ^ 2)
  rw [show t ^ 2 + (4 * t) ^ 2 = 17 * t ^ 2 by ring] at h₁
  rw [show 17 * t ^ 2 + (4 * t) ^ 2 = 33 * t ^ 2 by ring] at h₂
  rw [show 33 * t ^ 2 + (4 * t) ^ 2 = (7 * t) ^ 2 by ring] at h₃
  linarith only [h₁, h₂, h₃]

private theorem density_translate_le {D : Finset ℕ} (hD : ∀ d ∈ D, 1 ≤ d) (i x : ℕ) :
    densitySum (shift i D) x ≤ densitySum D x := by
  unfold densitySum
  refine Finset.sum_le_sum ?_
  intro n hn
  rw [countDensity_shift]
  exact countDensity_antitone hD (Finset.mem_Icc.mp hn).1 (Nat.le_add_left _ _)

private theorem density_blocks_le {D : Finset ℕ} (hD : ∀ d ∈ D, 1 ≤ d) (i c x : ℕ) :
    densitySum (shift i D) (c * x) ≤ (c : ℝ) * densitySum D x := by
  refine (density_translate_le hD i _).trans ?_
  induction c with
  | zero => simp [densitySum]
  | succ c ih =>
    rw [Nat.succ_mul, densitySum_add, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih (density_translate_le hD _ _)

private theorem density_strict {D : Finset ℕ} (hD : ∀ d ∈ D, 1 ≤ d) {x : ℕ} (hx : 1 ≤ x) :
    0 < densitySum D x := by
  unfold densitySum
  refine Finset.sum_pos ?_ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
  intro n hn
  unfold countDensity
  refine Finset.prod_pos ?_
  intro d hd
  apply one_div_pos.mpr
  apply Real.log_pos
  exact_mod_cast (show 1 < n + d from Nat.add_le_add (Finset.mem_Icc.mp hn).1 (hD d hd))

private theorem scale_identity (a N S I : ℝ) (hi : 0 < I) :
    a * (N / S - I) = I * (a * N / (S * I) - a) := by
  rw [div_mul_eq_div_div, mul_sub I, mul_div_cancel₀ _ hi.ne', mul_div_assoc, mul_sub a,
    mul_comm I a]

private theorem scale_adjusted {t : ℕ} {D : Finset ℕ} (ht : 1 ≤ t)
    (hD : ∀ d ∈ D, 1 ≤ d) :
    (t : ℝ) ^ 2 * |adjusted D (t ^ 2)| =
      densitySum D (t ^ 2) * |idealScore t D - (t : ℝ) ^ 2| := by
  have hp := density_strict hD (show 1 ≤ t ^ 2 by nlinarith)
  have he : (t : ℝ) ^ 2 * adjusted D (t ^ 2) =
      densitySum D (t ^ 2) * (idealScore t D - (t : ℝ) ^ 2) := by
    unfold adjusted idealScore expectedHits
    exact scale_identity _ _ _ _ hp
  simpa only [abs_mul, abs_of_nonneg (sq_nonneg (t : ℝ)), abs_of_pos hp] using
    congrArg (fun z : ℝ => |z|) he

private theorem scale_block_le {t c : ℕ} {D : Finset ℕ} (ht : 1 ≤ t) (hc : 1 ≤ c)
    (hD : ∀ d ∈ D, 1 ≤ d) (i : ℕ) :
    (t : ℝ) ^ 2 * |adjusted (shift i D) ((c * t) ^ 2)| ≤
      densitySum D (t ^ 2) * |idealScore (c * t) (shift i D) - ((c * t : ℕ) : ℝ) ^ 2| := by
  have hp : 0 < (c : ℝ) ^ 2 := pow_pos (by exact_mod_cast (show 0 < c from hc)) _
  have hs : ∀ d ∈ shift i D, 1 ≤ d := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    exact (hD e he).trans (Nat.le_add_left _ _)
  have hb := density_blocks_le hD i (c ^ 2) (t ^ 2)
  rw [← mul_pow, Nat.cast_pow] at hb
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    _ = ((c * t : ℕ) : ℝ) ^ 2 * |adjusted (shift i D) ((c * t) ^ 2)| := by
      rw [Nat.cast_mul, mul_pow (c : ℝ) (t : ℝ) 2, mul_assoc ((c : ℝ) ^ 2) ((t : ℝ) ^ 2)]
    _ = densitySum (shift i D) ((c * t) ^ 2) *
        |idealScore (c * t) (shift i D) - ((c * t : ℕ) : ℝ) ^ 2| :=
      scale_adjusted (show 1 ≤ c * t from Nat.mul_le_mul hc ht) hs
    _ ≤ _ := (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans_eq (mul_assoc _ _ _)

private theorem abs_four (a b c d : ℝ) :
    |a - b - c - d| ≤ |a| + |b| + |c| + |d| := by
  linarith only [abs_sub a b, abs_sub (a - b) c, abs_sub (a - b - c) d]

/-- A pointwise estimate for every pattern with positive shifts. -/
theorem ideal_extend_row {t : ℕ} {D : Finset ℕ} (ht : 1 ≤ t) (hD : ∀ d ∈ D, 1 ≤ d) :
    |idealScore t D - (t : ℝ) ^ 2| ≤
      |idealScore (7 * t) D - ((7 * t : ℕ) : ℝ) ^ 2| +
      |idealScore (4 * t) (shift (33 * t ^ 2) D) - ((4 * t : ℕ) : ℝ) ^ 2| +
      |idealScore (4 * t) (shift (17 * t ^ 2) D) - ((4 * t : ℕ) : ℝ) ^ 2| +
      |idealScore (4 * t) (shift (t ^ 2) D) - ((4 * t : ℕ) : ℝ) ^ 2| := by
  have h₇ := scale_block_le ht (by decide : 1 ≤ 7) hD 0
  rw [show Composite194.shift 0 D = D by simp [Composite194.shift]] at h₇
  have h₄ := scale_block_le ht (by decide : 1 ≤ 4) hD
  apply (mul_le_mul_iff_right₀ (density_strict hD (show 1 ≤ t ^ 2 by nlinarith))).mp
  rw [← scale_adjusted ht hD, adjusted_prefix]
  refine (mul_le_mul_of_nonneg_left (abs_four _ _ _ _) (sq_nonneg _)).trans ?_
  simp only [mul_add]
  exact add_le_add (add_le_add (add_le_add h₇ (h₄ (33 * t ^ 2))) (h₄ (17 * t ^ 2))) (h₄ (t ^ 2))

private theorem four_sq {a b c d e : ℝ} (h : |a| ≤ |b| + |c| + |d| + |e|) :
    a ^ 2 ≤ 4 * (b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  calc
    _ ≤ (|b| + |c| + |d| + |e|) ^ 2 := hs
    _ ≤ 4 * (|b| ^ 2 + |c| ^ 2 + |d| ^ 2 + |e| ^ 2) := by
      nlinarith only [sq_nonneg (|b| - |c|), sq_nonneg (|d| - |e|),
        sq_nonneg ((|b| + |c|) - (|d| + |e|))]
    _ = _ := by simp only [sq_abs]

theorem family_shift_subset (k B i W : ℕ) (h : B + i ≤ W) :
    (family k B).image (shift i) ⊆ family k W := by
  intro E hE
  obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hE
  obtain ⟨hp, had⟩ := Finset.mem_filter.mp hD
  obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
  · intro d hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp (hs he)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [shift_card, hc]
  · intro p hpk
    rw [occupied_shift i D (Finset.mem_filter.mp hpk).2.pos]
    exact had p hpk

theorem family_shift_mass (k B i W : ℕ) (h : B + i ≤ W) (f : Finset ℕ → ℝ) (c : ℝ) :
    (∑ D ∈ family k B, (f (shift i D) - c) ^ 2) ≤ familyMass k W f c := by
  unfold familyMass
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun D => (f D - c) ^ 2)
    (family_shift_subset k B i W h) (fun _ _ _ => sq_nonneg _)
  rwa [Finset.sum_image (shift_injective i).injOn] at hs

/-- For B ≤ 16 t² the enlarged width is at most 4 (4t)² and 4 (7t)².
The finite estimate itself holds at every width. -/
theorem ideal_extend_mass (k t B : ℕ) (ht : 1 ≤ t) :
    familyMass k B (idealScore t) ((t : ℝ) ^ 2) ≤
      4 * (familyMass k (B + 33 * t ^ 2) (idealScore (7 * t)) (((7 * t : ℕ) : ℝ) ^ 2) +
        3 * familyMass k (B + 33 * t ^ 2) (idealScore (4 * t)) (((4 * t : ℕ) : ℝ) ^ 2)) := by
  let e (u : ℕ) (D : Finset ℕ) := (idealScore u D - (u : ℝ) ^ 2) ^ 2
  let W := B + 33 * t ^ 2
  have h₇ := familyMass_mono k (show B ≤ W by unfold W; omega)
    (idealScore (7 * t)) (((7 * t : ℕ) : ℝ) ^ 2)
  have h₄ (i : ℕ) (hi : B + i ≤ W) :=
    family_shift_mass k B i W hi (idealScore (4 * t)) (((4 * t : ℕ) : ℝ) ^ 2)
  calc
    _ ≤ ∑ D ∈ family k B, 4 * (e (7 * t) D + e (4 * t) (shift (33 * t ^ 2) D) +
        e (4 * t) (shift (17 * t ^ 2) D) + e (4 * t) (shift (t ^ 2) D)) := by
      unfold familyMass
      refine Finset.sum_le_sum ?_
      intro D hD
      have hs := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hD).1).1
      have hp : ∀ d ∈ D, 1 ≤ d := fun _ hd => (Finset.mem_Icc.mp (hs hd)).1
      exact four_sq (ideal_extend_row ht hp)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine (add_le_add (add_le_add (add_le_add h₇ (h₄ (33 * t ^ 2) le_rfl))
        (h₄ (17 * t ^ 2) (by unfold W; omega))) (h₄ (t ^ 2) (by unfold W; omega))).trans_eq ?_
      unfold W
      ring

end MasterPackage.HardyLittlewood.PrimeRoot
