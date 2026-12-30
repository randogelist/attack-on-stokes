import CollatzReciprocal20.Spine.Reduced
import CollatzReciprocal20.Spine.Binomial
import CollatzReciprocal20.Spine.Pair

/-! A fixed contraction suffices. No length-dependent rate for the
sum of prefix amplitudes is assumed. The suffix stays on its own level. -/

namespace CollatzRS20
open Finset
set_option maxHeartbeats 8000000

def pairLength (r : ℕ) := 2 * (9*r/10)

noncomputable def prefixAmp (m r i a : ℕ) : ℝ :=
  ‖ZMod.dft (wordLaw m i 1) (a : ZMod (3 * 3^r))‖ / 2^m

def BlockContraction (N : ℕ) : Prop :=
  ∃ R : ℕ, ∀ r > R, ∀ a : ℕ, ¬ 3 ∣ a →
    (∑ i ∈ range (r+1), prefixAmp (pairLength r) r i a) ≤ 1 / (2 * (20 : ℝ)^N)

theorem amp_le_mass (m r i a : ℕ) :
    prefixAmp m r i a ≤ (prefixLevel m i).card / (2 : ℝ)^m := by
  unfold prefixAmp
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [wordLaw_dft]
  refine (norm_sum_le _ _).trans ?_
  simp only [ZMod.stdAddChar_apply, Circle.norm_coe, sum_const, nsmul_eq_mul, mul_one, le_refl]

private theorem prefix_frequency (n m i k : ℕ) {D : ℕ} [NeZero D] :
    ZMod.dft (wordLaw m i (2^n)) (k : ZMod D) =
      ZMod.dft (wordLaw m i 1) (↑(2^n * k) : ZMod D) := by
  rw [wordLaw_dft, wordLaw_dft]
  refine sum_congr rfl ?_
  intro w _
  rw [one_mul, Nat.cast_mul, Nat.cast_mul]
  apply congrArg ZMod.stdAddChar
  apply congrArg Neg.neg
  ring

private theorem suffix_frequency (n r i k : ℕ) (hi : i ≤ r) :
    ZMod.dft (wordLaw n (r-i) (3^i)) (k : ZMod (3 * 3^r)) =
      ZMod.dft (wordLaw n (r-i) 1) (k : ZMod (3 * 3^(r-i))) := by
  -- Keep the suffix length fixed while transporting the ambient modulus.
  have he := congrArg (fun q : ℕ =>
    ZMod.dft (wordLaw n (r-i) (3^i)) (k : ZMod (3 * 3^q))) (Nat.add_sub_of_le hi).symm
  exact he.trans (wordLaw_cancel_scale n (r-i) i k)

theorem primitive_split_le (m n r k : ℕ) (hk : ¬3 ∣ k) :
    primitiveRatio r (m+n,0,k) ≤
      ∑ i ∈ range (r+1), primitiveRatio (r-i) (n,0,k) * prefixAmp m r i (2^n*k) := by
  let s (i : ℕ) : ZMod (3 * 3^r) → ℂ := wordLaw n (r-i) (3^i)
  let p (i : ℕ) : ZMod (3 * 3^r) → ℂ := wordLaw m i (2^n)
  have he : (wordLaw (m+n) r 1 : ZMod (3 * 3^r) → ℂ) =
      ∑ i ∈ range (r+1), bxmConvolution (s i) (p i) := by
    funext x
    rw [Finset.sum_apply]
    exact wordLaw_split m n r x
  rw [primitiveRatio_unscaled, if_neg hk, he, map_sum, Finset.sum_apply]
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [sum_div]
  refine sum_le_sum ?_
  intro i hi
  dsimp only [s, p, prefixAmp]
  rw [bxm_dft_convolution, norm_mul, suffix_frequency n r i k (Nat.le_of_lt_succ (mem_range.mp hi)),
    prefix_frequency, primitiveRatio_unscaled, if_neg hk, div_mul_div_comm, pow_add, mul_comm ((2:ℝ)^m)]


private theorem amp_tail {m r i N : ℕ} (hr : 0 < r) (hm : r ≤ m)
    {C : ℝ} (hC : (m : ℝ)^N * (prefixLevel m i).card ≤ C * 2^m) (a : ℕ) :
    prefixAmp m r i a ≤ C / (r : ℝ)^N := by
  refine (amp_le_mass _ _ _ _).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (show (r : ℝ) ≤ m by exact_mod_cast hm) N)
    (by positivity)).trans hC

private theorem amp_short {n r N : ℕ} (hr : 0 < r) (hn : r ≤ n)
    {C : ℝ} (hC : (n : ℝ)^(N+1) * (prefixLevel n r).card ≤ C * 2^n)
    (hc : 0 ≤ C) (k : ℕ) (hk : ¬3 ∣ k) :
    primitiveRatio r (n,0,k) ≤ 2*C / (r : ℝ)^N := by
  rw [primitiveRatio_unscaled, if_neg hk]
  refine (amp_tail hr hn hC k).trans ?_
  have h1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hp : (r:ℝ)^N ≤ (r:ℝ)^(N+1) := pow_le_pow_right₀ h1 (by omega)
  exact div_le_div₀ (by positivity) (by linarith : C ≤ 2*C) (by positivity) hp

private theorem amp_sum_bound {r N : ℕ} (hr : 0 < r) {C F : ℝ}
    (hC : 0 ≤ C) (hF : 0 ≤ F) (p f : ℕ → ℝ)
    (hp : (∑ i ∈ range (r+1), p i) ≤ 1 / (2 * (20 : ℝ)^N))
    (hf : ∀ i ≤ r, f i ≤ F * p i + C / (r : ℝ)^(N+1)) :
    (∑ i ∈ range (r+1), f i) ≤ F / (2 * (20 : ℝ)^N) + 2*C / (r : ℝ)^N := by
  refine (sum_le_sum (s := range (r+1))
    (fun i hi => hf i (Nat.le_of_lt_succ (mem_range.mp hi)))).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]
  refine add_le_add ?_ ?_
  · simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hp hF
  · have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
    calc
      _ ≤ 2 * (r : ℝ) * (C / (r : ℝ)^(N+1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by
        have hr0 : (0:ℝ) < r := by positivity
        rw [pow_succ]
        field_simp <;> ring

/-- Only one fixed contraction of the even prefix is needed. The
discarded levels are absorbed by the binomial theorem at power N+1. -/
theorem reduced_of_block {N : ℕ} (h : BlockContraction N) : ReducedStep N := by
  obtain ⟨R,hR⟩ := h
  obtain ⟨C,hC,hbin⟩ := bxm_binomial (N+1)
  refine ⟨R+10,2*C,by positivity,?_⟩
  intro r hr n hn k _ hk
  let m := pairLength r
  have hm : m = 2 * (9*r/10) := rfl
  have hr0 : 0 < r := by omega
  by_cases hshort : n < m
  · refine ⟨r-1,by omega,by omega,0,0,?_⟩
    refine (amp_short (N := N) hr0 hn (hbin n r (Or.inl (by omega))) hC k hk).trans ?_
    exact le_add_of_nonneg_left (div_nonneg (primitiveRatio_nonneg _ _) (by positivity))
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hshort)
  let a := 2^l * k
  have ha : ¬3 ∣ a := by
    intro hd
    rcases (show Nat.Prime 3 by decide).dvd_mul.mp hd with h2 | h3
    · exact (by decide : ¬3 ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h2)
    · exact hk h3
  let levels := (range r).filter (fun s => r ≤ 20*s)
  have he : levels.Nonempty := ⟨r-1, mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩⟩
  obtain ⟨s,hs,hmax⟩ := exists_max_image levels (fun j => primitiveRatio j (l,0,k)) he
  obtain ⟨hsr,hrs⟩ := mem_filter.mp hs
  refine ⟨s,mem_range.mp hsr,hrs,l,k,?_⟩
  rw [hl]
  refine (primitive_split_le m l r k hk).trans ?_
  refine amp_sum_bound hr0 hC (primitiveRatio_nonneg _ _) (prefixAmp m r · a)
    (fun i => primitiveRatio (r-i) (l,0,k) * prefixAmp m r i a) (hR r (by omega) a ha) ?_
  intro i hi
  have hp : 0 ≤ prefixAmp m r i a := by unfold prefixAmp; positivity
  by_cases hb : 51*m < 100*i ∨ 10*i < 3*m
  · have hsmall := amp_tail (r := r) hr0 (by omega : r ≤ m) (hbin m i hb) a
    refine (mul_le_of_le_one_left hp (primitiveRatio_le_one _ _)).trans ?_
    exact hsmall.trans (le_add_of_nonneg_left (mul_nonneg (primitiveRatio_nonneg _ _) hp))
  · have hmem : r-i ∈ levels := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
    exact (mul_le_mul_of_nonneg_right (hmax (r-i) hmem) hp).trans
      (le_add_of_nonneg_right (by positivity))

end CollatzRS20
