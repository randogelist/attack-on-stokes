import URHConditional.Spine.S01.Spine.Forms
import Mathlib

/-! The C10 tolerance leaves seven elevenths of the frozen diagonal.
The comparison adapts the double-sum estimate in S01.Spine.Descent. -/
set_option autoImplicit false

namespace URHConditional.FRONTIER10A

open S01Core

section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def gapEntry (f : ℕ → K) (i j : ℕ) : K :=
  (f i + f j) / (11 + (i : K) + (j : K))

def gapForm (f : ℕ → K) {m : ℕ} (v : Fin m → K) : K :=
  ∑ i : Fin m, ∑ j : Fin m, v i * gapEntry f i.val j.val * v j

/-- In the paired square bound each coordinate occurs m times in each slot. -/
private theorem square_loss {m : ℕ} (B : K) (v : Fin m → K) :
    (∑ i : Fin m, ∑ j : Fin m, B * ((v i)^2 + (v j)^2)) =
      (2 * (m : K) * B) * (∑ i, (v i)^2) := by
  have row (i : Fin m) :
      (∑ j : Fin m, B * ((v i)^2 + (v j)^2)) =
        B * ((m : K) * (v i)^2 + (∑ j, (v j)^2)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [row]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem gap_bound (m : ℕ) (s f : ℕ → K) (T : K) (hT : 0 ≤ T)
    (hf : ∀ i : Fin m, |s i.val - f i.val| ≤ T / (m : K)^3)
    (v : Fin m → K) :
    gapForm f v ≤ gapForm s v +
      (2 * (m : K) * (T / (m : K)^3 / 11)) * (∑ i, (v i)^2) := by
  let B : K := T / (m : K)^3 / 11
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have diff (i j : Fin m) :
      |gapEntry s i.val j.val - gapEntry f i.val j.val| ≤ 2 * B := by
    have hd : (11 : K) ≤ 11 + (i.val : K) + (j.val : K) := by
      exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg i.val))
        (le_add_of_nonneg_right (Nat.cast_nonneg j.val))
    have hpos : (0 : K) < 11 + (i.val : K) + (j.val : K) := by positivity
    unfold gapEntry
    rw [← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    rw [show s i.val + s j.val - (f i.val + f j.val) =
        (s i.val - f i.val) + (s j.val - f j.val) by ring]
    refine le_trans (abs_add_le _ _) (le_trans (add_le_add (hf i) (hf j)) ?_)
    calc
      _ = 2 * B * 11 := by dsimp [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  have term (i j : Fin m) :
      v i * gapEntry f i.val j.val * v j ≤
        v i * gapEntry s i.val j.val * v j + B * ((v i)^2 + (v j)^2) := by
    have h : |v i * gapEntry s i.val j.val * v j -
        v i * gapEntry f i.val j.val * v j| ≤ B * ((v i)^2 + (v j)^2) := by
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
      calc
        _ ≤ |v i| * (2 * B) * |v j| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (diff i j) (abs_nonneg _)) (abs_nonneg _)
        _ = B * (2 * |v i| * |v j|) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hb
          nlinarith only [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    linarith only [(abs_le.mp h).1]
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m,
          (v i * gapEntry s i.val j.val * v j + B * ((v i)^2 + (v j)^2)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => term i j
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      exact congrArg (fun z => gapForm s v + z) (square_loss B v)

end

private theorem split_diagonal (c : Code) (m : ℕ) (v : Fin m → ℚ) :
    form c m v =
      gapForm (sample c m) v + ((m : ℚ)⁻¹)^2 * (∑ i, (v i)^2) := by
  have row (i : Fin m) :
      (∑ j : Fin m, v i * grid c m i.val j.val * v j) =
      (∑ j : Fin m, v i * gapEntry (sample c m) i.val j.val * v j) +
      ((m : ℚ)⁻¹)^2 * (v i)^2 := by
    change (∑ j : Fin m, v i * (gapEntry (sample c m) i.val j.val +
      (if i.val = j.val then ((m : ℚ)⁻¹)^2 else 0)) * v j) = _
    simp_rw [mul_add, add_mul]
    rw [Finset.sum_add_distrib]
    apply congrArg (fun z : ℚ =>
      (∑ j : Fin m, v i * gapEntry (sample c m) i.val j.val * v j) + z)
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]
      ring
    · intro j _ hji
      have h : i.val ≠ j.val := fun e => hji (Fin.ext e.symm)
      simp [h]
    · simp
  unfold form gapForm
  simp_rw [row]
  rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- A scalar error of T/m³ costs at most 2T/(11m²) in the quadratic form. -/
theorem form_margin_at (c : Code) (m : ℕ) (hm : 0 < m) (f : ℕ → ℚ)
    (T : ℚ) (hT : 0 ≤ T)
    (hf : ∀ i : Fin m, |sample c m i.val - f i.val| ≤ T / (m : ℚ)^3)
    (v : Fin m → ℚ) :
    (∑ i : Fin m, ∑ j : Fin m,
      v i * ((f i.val + f j.val) / (11 + (i.val : ℚ) + (j.val : ℚ))) * v j) +
      (11 - 2 * T) / (11 * (m : ℚ)^2) * (∑ i : Fin m, (v i)^2) ≤ form c m v := by
  change gapForm f v + (11 - 2 * T) / (11 * (m : ℚ)^2) * (∑ i, (v i)^2) ≤ form c m v
  have mp : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have coeff : 2 * (m : ℚ) * (T / (m : ℚ)^3 / 11) + (11 - 2 * T) / (11 * (m : ℚ)^2) =
      ((m : ℚ)⁻¹)^2 := by
    field_simp <;> ring
  calc
    _ ≤ (gapForm (sample c m) v +
        (2 * (m : ℚ) * (T / (m : ℚ)^3 / 11)) * (∑ i, (v i)^2)) +
          (11 - 2 * T) / (11 * (m : ℚ)^2) * (∑ i, (v i)^2) :=
      add_le_add (gap_bound m (sample c m) f T hT hf v) le_rfl
    _ = _ := by
      rw [split_diagonal, ← coeff]
      ring

theorem form_margin (c : Code) (m : ℕ) (hm : 0 < m) (f : ℕ → ℚ)
    (hf : ∀ i : Fin m, |sample c m i.val - f i.val| ≤ 2 / (m : ℚ)^3)
    (v : Fin m → ℚ) :
    (∑ i : Fin m, ∑ j : Fin m,
      v i * ((f i.val + f j.val) / (11 + (i.val : ℚ) + (j.val : ℚ))) * v j) +
      7 / (11 * (m : ℚ)^2) * (∑ i : Fin m, (v i)^2) ≤ form c m v := by
  have h := form_margin_at c m hm f 2 (by norm_num) hf v
  rw [show (11 : ℚ) - 2 * 2 = 7 by norm_num] at h
  exact h

/-- The same entrywise estimate with real comparison samples.
No analytic continuation is used. -/
theorem real_margin_at (c : Code) (m : ℕ) (hm : 0 < m) (f : ℕ → ℝ)
    (T : ℝ) (hT : 0 ≤ T)
    (hf : ∀ i : Fin m, |(sample c m i.val : ℝ) - f i.val| ≤ T / (m : ℝ)^3)
    (v : Fin m → ℚ) :
    gapForm f (fun i => (v i : ℝ)) +
      (11 - 2 * T) / (11 * (m : ℝ)^2) * (∑ i : Fin m, (v i : ℝ)^2) ≤ (form c m v : ℝ) := by
  let s : ℕ → ℝ := fun i => sample c m i
  let w : Fin m → ℝ := fun i => v i
  have splitR : (form c m v : ℝ) =
      gapForm s w + ((m : ℝ)⁻¹)^2 * (∑ i, (w i)^2) := by
    have e := congrArg (fun x : ℚ => (x : ℝ)) (split_diagonal c m v)
    dsimp only [gapForm, gapEntry] at e
    push_cast at e
    exact e
  have mp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have coeff : 2 * (m : ℝ) * (T / (m : ℝ)^3 / 11) + (11 - 2 * T) / (11 * (m : ℝ)^2) =
      ((m : ℝ)⁻¹)^2 := by
    field_simp <;> ring
  change gapForm f w + (11 - 2 * T) / (11 * (m : ℝ)^2) * (∑ i, (w i)^2) ≤ _
  calc
    _ ≤ (gapForm s w +
        (2 * (m : ℝ) * (T / (m : ℝ)^3 / 11)) * (∑ i, (w i)^2)) +
          (11 - 2 * T) / (11 * (m : ℝ)^2) * (∑ i, (w i)^2) :=
      add_le_add (gap_bound m s f T hT hf w) le_rfl
    _ = _ := by
      rw [splitR, ← coeff]
      ring

end URHConditional.FRONTIER10A
