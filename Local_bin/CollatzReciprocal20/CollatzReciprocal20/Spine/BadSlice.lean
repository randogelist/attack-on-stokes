import CollatzReciprocal20.Spine.Law
import CollatzReciprocal20.Spine.Binomial

/-!
For a discarded pair of levels, no cancellation in the DFT is needed.
Translation preserves the counting norm. Combining the coefficient of
the unshifted value before applying the triangle inequality gives factor 4.
-/

set_option maxHeartbeats 4000000

namespace CollatzRS20
open Finset

/-- Concatenation injects each specified pair of levels into its total level. -/
theorem prefixLevel_product_le (m n h i : ℕ) (hi : i ≤ h) :
    (prefixLevel m i).card * (prefixLevel n (h-i)).card ≤ (prefixLevel (m+n) h).card := by
  rw [← card_product]
  refine Finset.card_le_card_of_injOn (splitEquiv m n) ?_ ?_
  · rintro ⟨u,v⟩ huv
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [split_ones, (mem_filter.mp hu).2, (mem_filter.mp hv).2, Nat.add_sub_of_le hi]
  · intro p _ q _ he
    exact (splitEquiv m n).injective he

private theorem bad_norm_shift {D : ℕ} [NeZero D] (p : ZMod D → ℂ) (a : ZMod D) :
    (∑ x, ‖p (x+a)‖) = ∑ x, ‖p x‖ :=
  Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

theorem bxm_convolution_l1 {D : ℕ} [NeZero D] (s p : ZMod D → ℂ) :
    (∑ x, ‖bxmConvolution s p x‖) ≤ (∑ v, ‖s v‖) * ∑ x, ‖p x‖ := by
  calc
    _ ≤ ∑ x : ZMod D, ∑ v : ZMod D, ‖s v * p (x-v)‖ := by
      refine sum_le_sum ?_
      intro x _
      exact norm_sum_le univ (fun v => s v * p (x-v))
    _ = _ := by
      rw [sum_comm, sum_mul]
      refine sum_congr rfl ?_
      intro v _
      simp only [norm_mul, ← mul_sum, sub_eq_add_neg, bad_norm_shift]

theorem bxm_residual_l1 {q : ℕ} [NeZero (3*q)] (g : ZMod (3*q) → ℂ) :
    (∑ x, ‖bxmResidual (q := q) g x‖) ≤ 4 * ∑ x, ‖g x‖ := by
  let c : ZMod (3*q) := q
  calc
    _ ≤ ∑ x : ZMod (3*q), (2 * ‖g x‖ + ‖g (x+c)‖ + ‖g (x+2*c)‖) := by
      refine sum_le_sum ?_
      intro x _
      have he : bxmResidual (q := q) g x = 2 * g x - g (x+c) - g (x+2*c) := by
        dsimp only [bxmResidual, c]
        ring
      rw [he]
      calc
        _ ≤ ‖(2 : ℂ) * g x‖ + ‖g (x+c)‖ + ‖g (x+2*c)‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ = _ := by rw [norm_mul, Complex.norm_ofNat 2]
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum,
        bad_norm_shift g c, bad_norm_shift g (2*c)]
      ring

private theorem bad_wordLaw_l1 (D : ℕ) [NeZero D] (m i a : ℕ) :
    (∑ x : ZMod D, ‖wordLaw m i a x‖) ≤ (prefixLevel m i).card := by
  have he (z x : ZMod D) : ‖if z = x then (1 : ℂ) else 0‖ =
      if z = x then (1 : ℝ) else 0 := by by_cases h : z = x <;> simp [h]
  calc
    _ ≤ ∑ x : ZMod D, ∑ u ∈ prefixLevel m i,
          ‖if (↑(a * wordNum u) : ZMod D) = x then (1 : ℂ) else 0‖ := by
      refine sum_le_sum ?_
      intro x _
      exact norm_sum_le (prefixLevel m i) (fun u =>
        if (↑(a * wordNum u) : ZMod D) = x then (1 : ℂ) else 0)
    _ = _ := by
      rw [sum_comm]
      simp [he]

/-- The uniform estimate includes empty levels. -/
theorem bad_slice_four (m n h i : ℕ) :
    (∑ x : ZMod (3 * 3^h), ‖bxmResidual (q := 3^h)
      (bxmConvolution (wordLaw n (h-i) (3^i)) (wordLaw m i (2^n))) x‖) ≤
      4 * ((prefixLevel m i).card : ℝ) * (prefixLevel n (h-i)).card := by
  let s := wordLaw (D := 3 * 3^h) n (h-i) (3^i)
  let p := wordLaw (D := 3 * 3^h) m i (2^n)
  calc
    _ ≤ 4 * ∑ x, ‖bxmConvolution s p x‖ :=
      bxm_residual_l1 (q := 3^h) (bxmConvolution s p)
    _ ≤ 4 * ((∑ v, ‖s v‖) * ∑ x, ‖p x‖) :=
      mul_le_mul_of_nonneg_left (bxm_convolution_l1 s p) (by norm_num)
    _ ≤ 4 * (((prefixLevel n (h-i)).card : ℝ) * (prefixLevel m i).card) :=
      mul_le_mul_of_nonneg_left (mul_le_mul
        (bad_wordLaw_l1 (3 * 3^h) n (h-i) (3^i))
        (bad_wordLaw_l1 (3 * 3^h) m i (2^n))
        (sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)) (by norm_num)
    _ = _ := by ring

/-- The factor 6 version matches the uncombined three-lift triangle estimate. -/
theorem bad_slice (m n h i : ℕ) (hi : i ≤ h) :
    (∑ x : ZMod (3 * 3^h), ‖bxmResidual (q := 3^h)
      (bxmConvolution (wordLaw n (h-i) (3^i)) (wordLaw m i (2^n))) x‖) ≤
      6 * ((prefixLevel m i).card : ℝ) * (prefixLevel n (h-i)).card := by
  refine (bad_slice_four m n h i).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 6) (by positivity)) (by positivity)

end CollatzRS20
