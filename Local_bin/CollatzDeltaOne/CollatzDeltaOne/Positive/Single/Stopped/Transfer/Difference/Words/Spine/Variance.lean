import CollatzUniformPrefixBound.Spine.Block

/-!
For a fixed initial word v, the remaining n fair bits have a binomial
odd count with variance n/4. The extra half step in the odd length
case is included in the bound j+1 on the displacement of its mean.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Steering
open Finset CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 1000000

def countWeight (s b : ℕ) : ℝ := 1 + ((b:ℝ)-s)^2 / (s:ℝ)

theorem countWeight_pos {s b : ℕ} : 0 < countWeight s b := by
  unfold countWeight
  exact zero_lt_one.trans_le (le_add_of_nonneg_right
    (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))

/-- The fair second moment before normalization, with arbitrary shift. -/
theorem shifted_second_moment (n : ℕ) (x : ℝ) :
    (∑ u : Word n, ((wt u : ℝ) + x)^2) =
      (2:ℝ)^n * ((n:ℝ)/4 + ((n:ℝ)/2 + x)^2) := by
  induction n generalizing x with
  | zero => simp [wt, Word, Fintype.card_fun]
  | succ n ih =>
    calc
      _ = (∑ u : Word n, ((wt u : ℝ) + x)^2) +
          (∑ u : Word n, ((wt u : ℝ) + (1+x))^2) := by
        rw [CollatzUniformPrefixBound.sum_cons n, ← sum_add_distrib]
        refine sum_congr rfl ?_
        intro u _
        simp only [wt_head, Bool.toNat_false, Bool.toNat_true, Nat.cast_add,
          Nat.cast_zero, Nat.cast_one, add_zero, add_assoc]
      _ = _ := by
        rw [ih x, ih (1+x), Nat.cast_succ, pow_succ (2:ℝ) n]
        ring

theorem suffix_weight {j s n : ℕ} (hs : 0 < s)
    (hn : n+2*j = 2*s ∨ n+2*j+1 = 2*s) (hj : 50*((j:ℝ)+1)^2 ≤ s)
    (v : Word (2*j)) :
    (∑ u : Word n, countWeight s (wt u + wt v)) ≤ (152/100:ℝ)*2^n := by
  let x := (wt v : ℝ) - s
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have h₁ : (n:ℝ) + 2*(j:ℝ) ≤ 2*(s:ℝ) := by
    exact_mod_cast (show n+2*j ≤ 2*s by omega)
  have h₂ : 2*(s:ℝ) ≤ (n:ℝ) + 2*(j:ℝ) + 1 := by
    exact_mod_cast (show 2*s ≤ n+2*j+1 by omega)
  have hv : (wt v : ℝ) ≤ 2*(j:ℝ) := by exact_mod_cast wt_le v
  have hsq : ((n:ℝ)/2 + x)^2 ≤ ((j:ℝ)+1)^2 := by
    have hu : (n:ℝ)/2 + x ≤ (j:ℝ)+1 := by
      unfold x
      linarith only [h₁,hv]
    have hl : -((j:ℝ)+1) ≤ (n:ℝ)/2 + x := by
      unfold x
      linarith only [h₂,Nat.cast_nonneg (α := ℝ) (wt v)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  have hvar : ((n:ℝ)/4 + ((n:ℝ)/2 + x)^2) / s ≤ 52/100 := by
    rw [div_le_iff₀ hs']
    linarith only [h₁, hj, hsq, Nat.cast_nonneg (α := ℝ) j]
  have hcard : (∑ _u : Word n, (1:ℝ)) = 2^n := by
    simpa only [one_pow, show (1:ℝ)+1 = 2 by norm_num] using weight_moment n 1
  calc
    _ = (∑ _u : Word n, (1:ℝ)) + (∑ u : Word n, ((wt u : ℝ) + x)^2) / s := by
      rw [sum_div, ← sum_add_distrib]
      refine sum_congr rfl ?_
      intro u _
      unfold countWeight x
      rw [Nat.cast_add, add_sub_assoc]
    _ = (2:ℝ)^n * (1 + ((n:ℝ)/4 + ((n:ℝ)/2 + x)^2) / s) := by
      rw [hcard, shifted_second_moment n x, mul_add ((2:ℝ)^n) 1, mul_one,
        mul_div_assoc]
    _ ≤ _ := by
      rw [mul_comm (152/100:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith only [hvar]) (by positivity)

end CollatzDeltaOne.Positive.Single.Steering
end
