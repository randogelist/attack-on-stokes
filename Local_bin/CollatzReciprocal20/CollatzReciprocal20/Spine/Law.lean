import CollatzReciprocal20.Spine.BXM28
import CollatzReciprocal20.Spine.WordSplit
import CollatzReciprocal20.Spine.Projection

/-!
The counting measure of a scaled numerator at a fixed level. The split
is an exact convolution on the full residue ring. Each residual is
three times the difference from the average over the three lifts.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

namespace CollatzRS20
open Finset

noncomputable def wordLaw {D : ℕ} [NeZero D] (m i a : ℕ) (x : ZMod D) : ℂ :=
  ∑ u ∈ prefixLevel m i, if (↑(a * wordNum u) : ZMod D) = x then 1 else 0

section
variable {D : ℕ} [NeZero D]

theorem wordLaw_test (m i a : ℕ) (f : ZMod D → ℂ) :
    (∑ y : ZMod D, wordLaw m i a y * f y) =
      ∑ u ∈ prefixLevel m i, f (↑(a * wordNum u)) := by
  simp only [wordLaw, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro u _
  simp [ite_mul]

theorem wordLaw_dft (m i a : ℕ) (k : ZMod D) :
    ZMod.dft (wordLaw m i a) k =
      ∑ u ∈ prefixLevel m i, ZMod.stdAddChar (-((↑(a * wordNum u) : ZMod D) * k)) := by
  rw [ZMod.dft_apply]
  calc
    _ = ∑ y : ZMod D, wordLaw m i a y * ZMod.stdAddChar (-(y * k)) := by
      refine sum_congr rfl ?_
      intro y _
      rw [smul_eq_mul, mul_comm]
    _ = _ := wordLaw_test m i a (fun y : ZMod D => ZMod.stdAddChar (-(y * k)))

end

theorem wordLaw_split (m n h : ℕ) {D : ℕ} [NeZero D] (x : ZMod D) :
    wordLaw (m+n) h 1 x =
      ∑ i ∈ range (h+1),
        bxmConvolution (wordLaw n (h-i) (3^i)) (wordLaw m i (2^n)) x := by
  rw [wordLaw, sum_level_split_sub]
  refine sum_congr rfl ?_
  intro i _
  rw [bxmConvolution, wordLaw_test n (h-i) (3^i)
    (fun y : ZMod D => wordLaw m i (2^n) (x-y)), sum_comm]
  refine sum_congr rfl ?_
  intro v _
  rw [wordLaw]
  refine sum_congr rfl ?_
  intro u hu
  have hi : wordOnes u = i := (mem_filter.mp hu).2
  simp only [one_mul, split_num, hi, Nat.cast_add, eq_sub_iff_add_eq]

/-- Every natural coordinate is allowed, including representatives above
the modulus used for the two nontrivial lifts. -/
theorem wordLaw_offset (t h x : ℕ) :
    wordLaw t h 1 (x : ZMod (3 * 3^h)) = (offsetCount t h x : ℂ) := by
  rw [wordLaw, prefixLevel, sum_filter, offsetCount, Nat.cast_sum]
  refine sum_congr rfl ?_
  intro u _
  by_cases hu : wordOnes u = h
  · have hh : (↑(wordNum u) : ZMod (3 * 3^h)) = (x : ZMod (3 * 3^h)) ↔
        wordNum u ≡ x [MOD stride h] := by
      rw [ZMod.natCast_eq_natCast_iff] <;> rfl
    by_cases hm : wordNum u ≡ x [MOD stride h]
    · simp [hu, hm, hh.mpr hm]
    · simp [hu, hm, mt hh.mp hm]
  · simp [hu]

private theorem law_norm_diff (a b : ℕ) :
    (((a-b) + (b-a) : ℕ) : ℝ) = ‖(a : ℂ) - (b : ℂ)‖ := by
  rcases le_total b a with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, ← Nat.cast_sub h] <;> simp
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, norm_sub_rev, ← Nat.cast_sub h] <;> simp

theorem wordLaw_residual (t h x : ℕ) :
    (offsetError t h x : ℝ) =
      ‖bxmResidual (q := 3^h) (wordLaw t h 1) (x : ZMod (3 * 3^h))‖ := by
  rw [offsetError, law_norm_diff]
  apply congrArg (fun z : ℂ => ‖z‖)
  rw [Nat.cast_mul, threeLifts, Nat.cast_add, Nat.cast_add,
      ← wordLaw_offset t h x, ← wordLaw_offset t h (x + 3^h),
      ← wordLaw_offset t h (x + 3^h * 2), Nat.mul_comm (3^h) 2]
  simp only [bxmResidual, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

/-- The arithmetic absolute sum is exactly the complex residual norm with
the counting-measure convention. No analytic estimate is used here. -/
theorem variation_real (t : ℕ) :
    (offsetVariation t : ℝ) =
      ∑ h ∈ range (t+1), ∑ x : ZMod (3 * 3^h),
        ‖bxmResidual (q := 3^h) (wordLaw t h 1) x‖ := by
  rw [offsetVariation, Nat.cast_sum]
  refine sum_congr rfl ?_
  intro h _
  rw [Nat.cast_sum]
  refine sum_bij (fun i _ => (i : ZMod (3 * 3^h))) ?_ ?_ ?_ ?_
  · intro i _
    exact mem_univ _
  · intro i hi j hj hij
    change (i : ZMod (3 * 3^h)) = (j : ZMod (3 * 3^h)) at hij
    rw [ZMod.natCast_eq_natCast_iff] at hij
    exact hij.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  · intro x _
    exact ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
  · intro i _
    exact wordLaw_residual t h i

end CollatzRS20
