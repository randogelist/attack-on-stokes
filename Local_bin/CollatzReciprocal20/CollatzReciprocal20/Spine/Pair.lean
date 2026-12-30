import CollatzReciprocal20.Spine.Law

/-!
Two-bit step of BXM.1. The four prefix numerators for 00, 01, 10, 11
are 0, 1, 2, 5. The two singleton prefixes have the same continuation.
All Fourier transforms here use counting measure.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

namespace CollatzRS20
open Finset

variable {D : ℕ} [NeZero D]

theorem wordLaw_dft_scale (m i b a : ℕ) (k : ZMod D) :
    ZMod.dft (wordLaw m i b) ((a : ZMod D) * k) =
      ZMod.dft (wordLaw m i (a*b)) k := by
  rw [wordLaw_dft, wordLaw_dft]
  refine sum_congr rfl ?_
  intro u _
  have he : (↑(b * wordNum u) : ZMod D) * ((a : ZMod D) * k) =
      (↑(a*b * wordNum u) : ZMod D) * k := by
    simp only [Nat.cast_mul]
    ring
  rw [he]

/-- Scaled Fourier splitting, valid even when the multiplier is not a unit. -/
theorem wordLaw_dft_split (n m r a : ℕ) (k : ZMod D) :
    ZMod.dft (wordLaw (n+m) r a) k =
      ∑ i ∈ range (r+1), ZMod.dft (wordLaw m (r-i) (a * 3^i)) k *
        ZMod.dft (wordLaw n i (a * 2^m)) k := by
  have he : (wordLaw (n+m) r 1 : ZMod D → ℂ) =
      ∑ i ∈ range (r+1),
        bxmConvolution (wordLaw m (r-i) (3^i)) (wordLaw n i (2^m)) := by
    funext x
    rw [wordLaw_split]
    simp only [Finset.sum_apply]
  have hs := wordLaw_dft_scale (n+m) r 1 a k
  rw [Nat.mul_one] at hs
  rw [← hs, he, map_sum, Finset.sum_apply]
  refine sum_congr rfl ?_
  intro i _
  rw [bxm_dft_convolution, wordLaw_dft_scale, wordLaw_dft_scale]

private def pairEmpty : BWord 0 := fun j => Fin.elim0 j

private def pairBits (b c : Fin 2) : BWord 2 :=
  prefixCons b (prefixCons c pairEmpty)

private theorem pair_head_sum (m : ℕ) (f : BWord (m+1) → ℂ) :
    (∑ w : BWord (m+1), f w) =
      (∑ u : BWord m, f (prefixCons 0 u)) + ∑ u : BWord m, f (prefixCons 1 u) := by
  rw [← (prefixEquiv m).sum_comp f, Fintype.sum_prod_type, Fin.sum_univ_two] <;> rfl

private theorem pair_enum (f : BWord 2 → ℂ) :
    (∑ w : BWord 2, f w) =
      f (pairBits 0 0) + f (pairBits 0 1) + (f (pairBits 1 0) + f (pairBits 1 1)) := by
  have he : (univ : Finset (BWord 0)) = {pairEmpty} := by
    ext w
    have hw : w = pairEmpty := by funext i; exact Fin.elim0 i
    exact iff_of_true (mem_univ w) (mem_singleton.mpr hw)
  rw [pair_head_sum 1, pair_head_sum 0, pair_head_sum 0]
  simp only [he, sum_singleton, pairBits]

private theorem pair_transform (i b : ℕ) (k : ZMod D) :
    ZMod.dft (wordLaw 2 i b) k =
      (if 0 = i then 1 else 0) +
      (if 1 = i then ZMod.stdAddChar (-((b : ZMod D) * k)) +
        ZMod.stdAddChar (-((b : ZMod D) * k)) ^ 2 else 0) +
      (if 2 = i then ZMod.stdAddChar (-((b : ZMod D) * k)) ^ 5 else 0) := by
  let z : ZMod D := -((b : ZMod D) * k)
  have hc₂ : ZMod.stdAddChar (-((↑(b * 2) : ZMod D) * k)) = ZMod.stdAddChar z ^ 2 := by
    rw [show -((↑(b * 2) : ZMod D) * k) = z + z by dsimp [z]; push_cast; ring,
        AddChar.map_add_eq_mul, pow_two]
  have hc₅ : ZMod.stdAddChar (-((↑(b * 5) : ZMod D) * k)) = ZMod.stdAddChar z ^ 5 := by
    rw [show -((↑(b * 5) : ZMod D) * k) = (z + z) + (z + z) + z by dsimp [z]; push_cast; ring]
    simp only [AddChar.map_add_eq_mul]
    ring
  rw [wordLaw_dft, prefixLevel, sum_filter, pair_enum]
  rw [show wordOnes (pairBits 0 0) = 0 by rfl, show wordNum (pairBits 0 0) = 0 by rfl,
      show wordOnes (pairBits 0 1) = 1 by rfl, show wordNum (pairBits 0 1) = 1 by rfl,
      show wordOnes (pairBits 1 0) = 1 by rfl, show wordNum (pairBits 1 0) = 2 by rfl,
      show wordOnes (pairBits 1 1) = 2 by rfl, show wordNum (pairBits 1 1) = 5 by rfl]
  rw [hc₂, hc₅]
  simp only [Nat.mul_zero, Nat.cast_zero, zero_mul, neg_zero, AddChar.map_zero_eq_one,
    Nat.mul_one, z]
  split_ifs <;> ring

private theorem pair_collect (f : ℕ → ℂ) (z : ℂ) (r : ℕ) :
    (∑ i ∈ range (r+1), f i * ((if 0 = i then 1 else 0) +
      (if 1 = i then z + z^2 else 0) + (if 2 = i then z^5 else 0))) =
      f 0 + (if 1 ≤ r then f 1 * (z + z^2) else 0) +
        (if 2 ≤ r then f 2 * z^5 else 0) := by
  simp only [mul_add, mul_ite, mul_zero, mul_one, sum_add_distrib, sum_ite_eq,
    mem_range, Nat.lt_succ_iff, Nat.zero_le, if_true]

noncomputable def pairPhase (m a : ℕ) (k : ZMod D) : ℂ :=
  ZMod.stdAddChar (-((↑(a * 2^m) : ZMod D) * k))

theorem pairPhase_norm (m a : ℕ) (k : ZMod D) : ‖pairPhase m a k‖ = 1 := by
  simp only [pairPhase, ZMod.stdAddChar_apply, Circle.norm_coe]

/-- The two singleton prefixes contribute exactly the same suffix transform. -/
theorem wordLaw_pair_grouped (m r a : ℕ) (k : ZMod D) :
    ZMod.dft (wordLaw (2+m) r a) k =
      ZMod.dft (wordLaw m r a) k +
      (if 1 ≤ r then ZMod.dft (wordLaw m (r-1) (a*3)) k *
        (pairPhase m a k + pairPhase m a k ^ 2) else 0) +
      (if 2 ≤ r then ZMod.dft (wordLaw m (r-2) (a*9)) k * pairPhase m a k ^ 5 else 0) := by
  rw [wordLaw_dft_split]
  simp only [pair_transform]
  have hc := pair_collect (fun i => ZMod.dft (wordLaw m (r-i) (a * 3^i)) k)
    (pairPhase m a k) r
  simpa only [pairPhase, Nat.sub_zero, pow_zero, Nat.mul_one, pow_one,
    show (3 : ℕ)^2 = 9 by decide] using hc

/-- All four terms with explicit guards, so the r=0 and r=1 cases
never count a negative suffix level as level zero. -/
theorem wordLaw_pair (m r a : ℕ) (k : ZMod D) :
    ZMod.dft (wordLaw (2+m) r a) k =
      ZMod.dft (wordLaw m r a) k +
      (if 1 ≤ r then ZMod.dft (wordLaw m (r-1) (a*3)) k * pairPhase m a k else 0) +
      (if 1 ≤ r then ZMod.dft (wordLaw m (r-1) (a*3)) k * pairPhase m a k ^ 2 else 0) +
      (if 2 ≤ r then ZMod.dft (wordLaw m (r-2) (a*9)) k * pairPhase m a k ^ 5 else 0) := by
  rw [wordLaw_pair_grouped]
  split_ifs <;> ring

/-- The exact singleton multiplier on the unnormalized Fourier sum
has magnitude |1+z|. The 00 and 11 multipliers have unit magnitude. -/
theorem wordLaw_pair_norm (m r a : ℕ) (k : ZMod D) :
    ‖ZMod.dft (wordLaw (2+m) r a) k‖ ≤
      ‖ZMod.dft (wordLaw m r a) k‖ +
      (if 1 ≤ r then ‖ZMod.dft (wordLaw m (r-1) (a*3)) k‖ * ‖1 + pairPhase m a k‖ else 0) +
      (if 2 ≤ r then ‖ZMod.dft (wordLaw m (r-2) (a*9)) k‖ else 0) := by
  rw [wordLaw_pair_grouped]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    by_cases h : 1 ≤ r
    · rw [if_pos h, if_pos h, norm_mul,
          show pairPhase m a k + pairPhase m a k ^ 2 =
            pairPhase m a k * (1 + pairPhase m a k) by ring,
          norm_mul, pairPhase_norm, one_mul]
    · simp [h]
  · by_cases h : 2 ≤ r
    · rw [if_pos h, if_pos h, norm_mul, norm_pow, pairPhase_norm, one_pow, mul_one]
    · simp [h]

end CollatzRS20
