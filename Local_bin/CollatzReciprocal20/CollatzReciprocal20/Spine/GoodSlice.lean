import CollatzReciprocal20.Spine.Law
import CollatzReciprocal20.Spine.Parseval

/-!
One retained slice of BXM (28). Multiplying all prefix numerators by
the dyadic suffix length factor permutes the residue classes. The
first-moment estimate therefore bounds the entire prefix energy. The
primitive Fourier estimate on the suffix is the only cancellation input.
-/

set_option maxHeartbeats 3000000

namespace CollatzRS20
open Finset

/-- A unit multiplier only relabels the fibres of the numerator. -/
theorem wordLaw_energy_eq {D : ℕ} [NeZero D] (m i a : ℕ) (hcop : D.Coprime a) :
    (∑ x : ZMod D, ‖wordLaw m i a x‖ ^ 2) =
      ((∑ x ∈ range D, (prefixFiber m i D x).card ^ 2 : ℕ) : ℝ) := by
  let φ : ℕ → ZMod D := fun x => ↑(a * x)
  have he (u v : ℕ) : φ u = φ v ↔ u ≡ v [MOD D] := by
    change (↑(a * u) : ZMod D) = (↑(a * v) : ZMod D) ↔ _
    rw [ZMod.natCast_eq_natCast_iff]
    exact ⟨Nat.ModEq.cancel_left_of_coprime hcop, fun h => h.mul_left a⟩
  have hi : Set.InjOn φ (↑(range D) : Set ℕ) := by
    intro u hu v hv huv
    exact ((he u v).mp huv).eq_of_lt_of_lt (mem_range.mp hu) (mem_range.mp hv)
  have hfull : (range D).image φ = (univ : Finset (ZMod D)) := by
    refine eq_of_subset_of_card_le (subset_univ _) ?_
    rw [card_image_of_injOn hi, card_univ, ZMod.card, card_range] <;> exact le_rfl
  rw [← hfull, sum_image hi, Nat.cast_sum]
  refine sum_congr rfl ?_
  intro x hx
  have hh (u : BWord m) :
      (↑(a * wordNum u) : ZMod D) = φ x ↔ wordNum u % D = x := by
    change φ (wordNum u) = φ x ↔ _
    rw [he, Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hx)]
  have hc : wordLaw m i a (φ x) = ((prefixFiber m i D x).card : ℂ) := by
    unfold wordLaw prefixFiber
    simp only [hh]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hc, Complex.norm_natCast, Nat.cast_pow]

/-- A convenient integral upper bound for the square root of the prefix
energy. The stronger estimate with factor (m+2)/2 holds before rounding. -/
theorem wordLaw_prefix_energy (m n h i : ℕ) (hle : 3 * 3^h ≤ 2^m) :
    ((3 * 3^h : ℕ) : ℝ) *
      (∑ x : ZMod (3 * 3^h), ‖wordLaw m i (2^n) x‖ ^ 2) ≤
        (((m : ℝ) + 2) * 2^m)^2 := by
  rw [wordLaw_energy_eq m i (2^n) (D := 3 * 3^h) (stride_coprime h n)]
  let A := ∑ x ∈ range (3 * 3^h), (prefixFiber m i (3 * 3^h) x).card ^ 2
  have hb : 2 * (3 * 3^h) * A ≤ (2 + m) * (2^m)^2 :=
    prefixFiber_energy m i _ (stride_pos h) hle
  have hn : (3 * 3^h) * A ≤ ((m + 2) * 2^m)^2 := by
    calc
      _ ≤ 2 * (3 * 3^h) * A := by rw [Nat.mul_assoc 2 (3 * 3^h) A]; omega
      _ ≤ (2 + m) * (2^m)^2 := hb
      _ ≤ _ := by
        rw [mul_pow, Nat.add_comm 2 m]
        exact Nat.mul_le_mul_right _ (by nlinarith : m + 2 ≤ (m + 2)^2)
  change ((3 * 3^h : ℕ) : ℝ) * (A : ℝ) ≤ _
  exact_mod_cast hn

/-- The suffix transform is needed only for primitive frequencies. -/
theorem good_slice (m n h i : ℕ) (hle : 3 * 3^h ≤ 2^m) (ε : ℝ) (hε : 0 ≤ ε)
    (hs : ∀ k : ZMod (3 * 3^h), ¬ 3 ∣ k.val →
      ‖ZMod.dft (wordLaw n (h-i) (3^i)) k‖ ≤ ε) :
    (∑ x : ZMod (3 * 3^h), ‖bxmResidual (q := 3^h)
      (bxmConvolution (wordLaw n (h-i) (3^i)) (wordLaw m i (2^n))) x‖) ≤
      3 * ε * ((m : ℝ) + 2) * 2^m := by
  let s : ZMod (3 * 3^h) → ℂ := wordLaw n (h-i) (3^i)
  let p : ZMod (3 * 3^h) → ℂ := wordLaw m i (2^n)
  let g := bxmResidual (q := 3^h) (bxmConvolution s p)
  have hd : ∀ k : ZMod (3 * 3^h), ‖ZMod.dft g k‖ ≤ 3 * ε * ‖ZMod.dft p k‖ :=
    bxm_dft_bound (q := 3^h) s p ε hε
      (fun k hk => hs k (mt (bxm_inactive_iff (q := 3^h) k).mpr hk))
  have hl : 0 ≤ ∑ x, ‖g x‖ := sum_nonneg (fun _ _ => norm_nonneg _)
  apply (sq_le_sq₀ hl (by positivity : 0 ≤ 3 * ε * ((m : ℝ) + 2) * 2^m)).mp
  calc
    _ ≤ (3 * ε)^2 * ((3 * 3^h : ℕ) : ℝ) * ∑ x, ‖p x‖ ^ 2 :=
      l1_sq_le_of_dft g p (3 * ε) (by positivity) hd
    _ ≤ (3 * ε)^2 * (((m : ℝ) + 2) * 2^m)^2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (wordLaw_prefix_energy m n h i hle) (sq_nonneg _)
    _ = _ := by ring

end CollatzRS20
