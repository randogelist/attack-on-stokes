import URHStage01.main
/-! Finite pairing comparison adapted from the private S01Core.Descent proof.
Here the comparison function is a rational sum of atoms. -/
set_option autoImplicit false
noncomputable section
namespace FRONTIER10B.C10
open URHConditional URHConditional.S01Core
def entry (f : ℕ → ℚ) (i j : ℕ) : ℚ :=
  (f i + f j) / (11 + (i : ℚ) + (j : ℚ))

def pairing (f : ℕ → ℚ) {m : ℕ} (v : Fin m → ℚ) : ℚ :=
  ∑ i : Fin m, ∑ j : Fin m, v i * entry f i.val j.val * v j

theorem separate_diag (c : Code) (n : ℕ) {m : ℕ} (v : Fin m → ℚ) :
    (∑ i : Fin m, ∑ j : Fin m, v i * grid c n i.val j.val * v j) =
      pairing (sample c n) v + ((n : ℚ)⁻¹)^2 * (∑ i, (v i)^2) := by
  have row (i : Fin m) :
      (∑ j : Fin m, v i * grid c n i.val j.val * v j) =
      (∑ j : Fin m, v i * entry (sample c n) i.val j.val * v j) +
      ((n : ℚ)⁻¹)^2 * (v i)^2 := by
    change (∑ j : Fin m, v i * (entry (sample c n) i.val j.val +
      (if i.val = j.val then ((n : ℚ)⁻¹)^2 else 0)) * v j) = _
    simp_rw [mul_add, add_mul]
    rw [Finset.sum_add_distrib]
    apply congrArg (fun z : ℚ => (∑ j : Fin m, v i * entry (sample c n) i.val j.val * v j) + z)
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]
      ring
    · intro j _ hji
      have h : i.val ≠ j.val := fun e => hji (Fin.ext e.symm)
      simp [h]
    · simp
  unfold pairing
  simp_rw [row]
  rw [Finset.sum_add_distrib, Finset.mul_sum]

theorem comparePairing (f g : ℕ → ℚ) {m : ℕ} (a : ℚ) (ha : 0 ≤ a)
    (stable : ∀ i : Fin m, |f i.val - g i.val| ≤
      a) (v : Fin m → ℚ) :
    pairing g v ≤ pairing f v +
      (2 * (m : ℚ) * (a / 11)) * (∑ i, (v i)^2) := by
  let B : ℚ := a / 11
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have diff (i j : Fin m) :
      |entry f i.val j.val - entry g i.val j.val| ≤ 2 * B := by
    have hd : (11 : ℚ) ≤ 11 + (i.val : ℚ) + (j.val : ℚ) := by
      exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg i.val))
        (le_add_of_nonneg_right (Nat.cast_nonneg j.val))
    have hpos : (0 : ℚ) < 11 + (i.val : ℚ) + (j.val : ℚ) := by positivity
    unfold entry
    rw [← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    rw [show f i.val + f j.val -
          (g i.val + g j.val) =
        (f i.val - g i.val) +
          (f j.val - g j.val) by ring]
    refine le_trans (abs_add_le _ _) (le_trans (add_le_add (stable i) (stable j)) ?_)
    calc
      _ = 2 * B * 11 := by dsimp [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  have term (i j : Fin m) :
      v i * entry g i.val j.val * v j ≤
        v i * entry f i.val j.val * v j + B * ((v i)^2 + (v j)^2) := by
    have h : |v i * entry f i.val j.val * v j - v i * entry g i.val j.val * v j| ≤
        B * ((v i)^2 + (v j)^2) := by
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
          (v i * entry f i.val j.val * v j + B * ((v i)^2 + (v j)^2)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => term i j
    _ = _ := by
      unfold pairing
      simp only [mul_add B, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      dsimp only [B]
      ring


end FRONTIER10B.C10
end
