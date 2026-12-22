import URHConditional.Spine.S01.SignStarts.Spine.Core

/-! Absorb the finite sample errors into the original diagonal. -/

set_option autoImplicit false
noncomputable section
namespace URHConditional.S01Core.SignStarts

private def rawEntry (c : Code) (N i j : ℕ) : ℚ :=
  (sample c N i + sample c N j) / (11 + (i : ℚ) + (j : ℚ))

private theorem split_diagonal {m : ℕ} (c : Code) (N : ℕ) (v : Fin m → ℚ) :
    block c N v =
      (∑ i : Fin m, ∑ j : Fin m, v i * rawEntry c N i.val j.val * v j) +
      ((N : ℚ)⁻¹)^2 * (∑ i, (v i)^2) := by
  have row (i : Fin m) :
      (∑ j : Fin m, v i * grid c N i.val j.val * v j) =
      (∑ j : Fin m, v i * rawEntry c N i.val j.val * v j) +
      ((N : ℚ)⁻¹)^2 * (v i)^2 := by
    change (∑ j : Fin m, v i * (rawEntry c N i.val j.val +
      (if i.val = j.val then ((N : ℚ)⁻¹)^2 else 0)) * v j) = _
    simp_rw [mul_add, add_mul]
    rw [Finset.sum_add_distrib]
    apply congrArg (fun z : ℚ => (∑ j : Fin m, v i * rawEntry c N i.val j.val * v j) + z)
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]
      ring
    · intro j _ hji
      have h : i.val ≠ j.val := fun e => hji (Fin.ext e.symm)
      simp [h]
    · simp
  unfold block
  simp_rw [row]
  rw [Finset.sum_add_distrib, Finset.mul_sum]

private theorem cast_block {m : ℕ} (c : Code) (N : ℕ) (w : Fin m → ℤ) :
    (block c N (fun i => (w i : ℚ)) : ℝ) =
      formR (fun i => (sample c N i : ℝ)) w +
      ((N : ℝ)⁻¹)^2 * (∑ i, (w i : ℝ)^2) := by
  rw [split_diagonal]
  unfold rawEntry formR
  push_cast <;> rfl

private def kernelEntry (s : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (s i + s j) / (11 + (i : ℝ) + (j : ℝ))

private theorem perturb_form {m : ℕ} (s t : ℕ → ℝ) (w : Fin m → ℤ)
    (a : ℝ) (ha : 0 ≤ a) (err : ∀ i, |s i - t i| ≤ a) :
    formR t w ≤ formR s w +
      (2 * (m : ℝ) * (a / 11)) * (∑ i, (w i : ℝ)^2) := by
  let B : ℝ := a / 11
  let v : Fin m → ℝ := fun i => (w i : ℝ)
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have diff (i j : Fin m) :
      |kernelEntry s i.val j.val - kernelEntry t i.val j.val| ≤ 2 * B := by
    have hd : (11 : ℝ) ≤ 11 + (i.val : ℝ) + (j.val : ℝ) := by
      exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg i.val))
        (le_add_of_nonneg_right (Nat.cast_nonneg j.val))
    have hpos : (0 : ℝ) < 11 + (i.val : ℝ) + (j.val : ℝ) := by positivity
    unfold kernelEntry
    rw [← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    rw [show s i.val + s j.val - (t i.val + t j.val) =
        (s i.val - t i.val) + (s j.val - t j.val) by ring]
    refine le_trans (abs_add_le _ _) (le_trans (add_le_add (err i.val) (err j.val)) ?_)
    calc
      _ = 2 * B * 11 := by dsimp [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  have term (i j : Fin m) :
      v i * kernelEntry t i.val j.val * v j ≤
        v i * kernelEntry s i.val j.val * v j + B * ((v i)^2 + (v j)^2) := by
    have h : |v i * kernelEntry s i.val j.val * v j -
        v i * kernelEntry t i.val j.val * v j| ≤ B * ((v i)^2 + (v j)^2) := by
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
  change (∑ i : Fin m, ∑ j : Fin m, v i * kernelEntry t i.val j.val * v j) ≤
    (∑ i : Fin m, ∑ j : Fin m, v i * kernelEntry s i.val j.val * v j) +
      (2 * (m : ℝ) * B) * (∑ i, (v i)^2)
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m,
          (v i * kernelEntry s i.val j.val * v j + B * ((v i)^2 + (v j)^2)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => term i j
    _ = _ := by
      simp only [mul_add B, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      ring

/-- The diagonal of the rational block pays for both sample errors.
This applies to the zero vector and to dimensions strictly below N. -/
theorem block_of_ideal {m N : ℕ} (e : EulerData) (w : Fin m → ℤ)
    (hN : 2 ≤ N) (hm : m ≤ N)
    (err : ∀ i, |(sample e.toCode N i : ℝ) - ideal e N i| ≤ 2 / (N : ℝ)^3)
    (good : 0 ≤ formR (ideal e N) w) :
    0 ≤ block e.toCode N (fun i => (w i : ℚ)) := by
  have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hmn : (m : ℝ) ≤ N := by exact_mod_cast hm
  have diag : 2 * (m : ℝ) * (2 / (N : ℝ)^3 / 11) ≤ ((N : ℝ)⁻¹)^2 := by
    calc
      _ ≤ 2 * (N : ℝ) * (2 / (N : ℝ)^3 / 11) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmn (by norm_num : (0 : ℝ) ≤ 2)) (by positivity)
      _ ≤ _ := by field_simp <;> norm_num <;> nlinarith
  have hE : 0 ≤ ∑ i, (w i : ℝ)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have bound := perturb_form (fun i => (sample e.toCode N i : ℝ)) (ideal e N) w
    (2 / (N : ℝ)^3) (by positivity) err
  have h : (0 : ℝ) ≤ (block e.toCode N (fun i => (w i : ℚ)) : ℝ) := by
    rw [cast_block]
    exact (good.trans bound).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right diag hE))
  exact_mod_cast h

end URHConditional.S01Core.SignStarts
end

#print axioms URHConditional.S01Core.SignStarts.block_of_ideal
