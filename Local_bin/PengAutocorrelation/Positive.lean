import Walk
import Majorization
import Mathlib.Data.Int.Interval

/-!
# From signed shifts to positive shifts

For a finite set of positive shifts, include both signs and zero. Evenness
doubles its sum, while the central terms cancel in the comparison. Applying
this to every subset gives the weak majorization needed for cubes.
-/

namespace Peng
open Finset

/-- Reindexing by a translation shows that the autocorrelation is even. -/
theorem autocorr_neg (Z : ℤ → ℝ) (n : ℤ) : autocorr Z (-n) = autocorr Z n := by
  calc
    _ = ∑ᶠ i, Z (i + -n) * Z ((i + -n) + n) := by
      refine finsum_congr fun i => ?_
      rw [add_assoc, neg_add_cancel, add_zero, mul_comm]
    _ = _ := finsum_comp_equiv (Equiv.addRight (-n)) (f := fun i => Z i * Z (i + n))

private def signedShifts (T : Finset ℤ) : Finset ℤ :=
  insert 0 (T ∪ T.image (fun n => -n))

private theorem signedShifts_spec (F : ℤ → ℝ) (he : ∀ n, F (-n) = F n)
    (T : Finset ℤ) (hp : ∀ n ∈ T, 0 < n) :
    (signedShifts T).card = 2 * T.card + 1 ∧
    (∑ n ∈ signedShifts T, F n) = F 0 + 2 * ∑ n ∈ T, F n := by
  have hi : Function.Injective (fun n : ℤ => -n) := neg_injective
  have hd : Disjoint T (T.image fun n => -n) := by
    refine disjoint_left.mpr fun n hn hi' => ?_
    obtain ⟨m, hm, heq⟩ := mem_image.mp hi'
    have hm' := hp m hm
    have hn' := hp n hn
    omega
  have h0 : (0 : ℤ) ∉ T ∪ T.image (fun n => -n) := by
    intro h
    rcases mem_union.mp h with h | h
    · exact lt_irrefl 0 (hp 0 h)
    · obtain ⟨m, hm, heq⟩ := mem_image.mp h
      have hm' := hp m hm
      omega
  unfold signedShifts
  constructor
  · rw [card_insert_of_notMem h0, card_union_of_disjoint hd, card_image_of_injective T hi]
    omega
  · rw [sum_insert h0, sum_union hd, sum_image hi.injOn]
    simp only [he, two_mul]

private theorem signedShifts_Icc (k : ℕ) :
    signedShifts (Icc 1 (k : ℤ)) = Icc (-(k : ℤ)) (k : ℤ) := by
  ext n
  simp only [signedShifts, mem_insert, mem_union, mem_image, mem_Icc]
  constructor
  · rintro (h | ⟨h₁, h₂⟩ | ⟨m, ⟨h₁, h₂⟩, he⟩) <;> omega
  · intro hn
    rcases lt_trichotomy n 0 with h | h | h
    · exact Or.inr (Or.inr ⟨-n, by omega, by omega⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by omega))

/-- The comparison on odd signed sets gives the linear comparison on every
positive set. No monotonicity of the second family is required. -/
theorem positive_sum_le_of_signed {F G : ℤ → ℝ}
    (hF : ∀ n, F (-n) = F n) (hG : ∀ n, G (-n) = G n) (h0 : F 0 = G 0)
    (hcmp : ∀ (k : ℕ) (U : Finset ℤ), U.card = 2 * k + 1 →
      (∑ n ∈ U, F n) ≤ ∑ n ∈ Icc (-(k : ℤ)) (k : ℤ), G n)
    (T : Finset ℤ) (hp : ∀ n ∈ T, 0 < n) :
    (∑ n ∈ T, F n) ≤ ∑ n ∈ Icc 1 (T.card : ℤ), G n := by
  obtain ⟨hc, hsum⟩ := signedShifts_spec F hF T hp
  have hr := (signedShifts_spec G hG (Icc 1 (T.card : ℤ))
    (fun n hn => by have := (mem_Icc.mp hn).1; omega)).2
  rw [signedShifts_Icc] at hr
  have h := hcmp T.card _ hc
  rw [hsum, hr, h0] at h
  linarith only [h]

/-- Every finite selection of positive autocorrelations has cubic sum bounded
by the equally long initial segment of the rearranged autocorrelation. -/
theorem autocorr_positive_cube_le {Z Zstar : ℤ → ℝ}
    (hZ : ∀ i, 0 ≤ Z i) (hZstar : ∀ i, 0 ≤ Zstar i)
    (h0 : autocorr Z 0 = autocorr Zstar 0)
    (hcmp : ∀ (k : ℕ) (U : Finset ℤ), U.card = 2 * k + 1 →
      (∑ n ∈ U, autocorr Z n) ≤ ∑ n ∈ Icc (-(k : ℤ)) (k : ℤ), autocorr Zstar n)
    (S : Finset ℤ) (hS : ∀ n ∈ S, 0 < n) :
    (∑ n ∈ S, autocorr Z n ^ 3) ≤ ∑ n ∈ Icc 1 (S.card : ℤ), autocorr Zstar n ^ 3 := by
  refine cube_le_of_majorization S (Icc 1 (S.card : ℤ)) (autocorr Z) (autocorr Zstar) ?_ ?_ ?_
  · exact fun n _ => finsum_nonneg fun i => mul_nonneg (hZ i) (hZ (i + n))
  · exact fun n _ => finsum_nonneg fun i => mul_nonneg (hZstar i) (hZstar (i + n))
  intro T hT
  refine ⟨Icc 1 (T.card : ℤ), ?_, ?_, ?_⟩
  · intro n hn
    have hc := card_le_card hT
    rw [mem_Icc] at hn ⊢
    omega
  · rw [Int.card_Icc]
    omega
  · exact positive_sum_le_of_signed (autocorr_neg Z) (autocorr_neg Zstar) h0 hcmp T
      (fun n hn => hS n (hT hn))

end Peng
