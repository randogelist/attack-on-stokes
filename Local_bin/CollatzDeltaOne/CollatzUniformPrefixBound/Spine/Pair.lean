import CollatzUniformPrefixBound.Spine.Energy

/-!
The four possible last pairs, in the order 00, 10, 01, 11, have
(weight, offset) equal to (0,0), (1,1), (1,2), (2,5). The two middle
phases combine before the triangle inequality.
-/
noncomputable section
namespace CollatzUniformPrefixBound
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def coeff (h : ℕ) (z : Res h) (t i j : ℕ) : ℝ :=
  ‖cyclicFT (sMass t h i j) z‖ / (2 : ℝ)^t

theorem coeff_nonneg (h : ℕ) (z : Res h) (t i j : ℕ) :
    0 ≤ coeff h z t i j := by
  unfold coeff
  positivity

private theorem phase_norm {h : ℕ} (u : Res h) : ‖ZMod.stdAddChar u‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem sMass_ft_sum (h : ℕ) (z : Res h) (t i j : ℕ) :
    cyclicFT (sMass t h i j) z =
      ∑ w ∈ slice t i, ZMod.stdAddChar (z * sMap t j h w) := by
  unfold cyclicFT sMass massAt
  simp only [Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro w _
  rw [sum_eq_single (sMap t j h w)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

theorem coeff_le_one (h : ℕ) (z : Res h) (t i j : ℕ) :
    coeff h z t i j ≤ 1 := by
  rw [coeff, div_le_iff₀ (by positivity), one_mul, sMass_ft_sum]
  refine (norm_sum_le _ _).trans ?_
  simp only [phase_norm, sum_const, nsmul_eq_mul, mul_one]
  exact slice_bound t i

private def term {h : ℕ} (z : Res h) (i j k x : ℕ) : ℂ :=
  if k = i then ZMod.stdAddChar (z * (3^j * (x : Res h))) else 0

private theorem sMass_ft_term (h : ℕ) (z : Res h) (t i j : ℕ) :
    cyclicFT (sMass t h i j) z =
      ∑ w : Word t, term z i j (wt w) (offset w) := by
  rw [sMass_ft_sum, slice, sum_filter] <;> rfl

private theorem two_bits (f : ℕ → ℕ → ℂ) :
    (∑ w : Word 2, f (wt w) (offset w)) =
      f 0 0 + f 1 1 + f 1 2 + f 2 5 := by
  rw [sum_cons 1, sum_cons 0]
  simp only [wt_head, offset_head]
  norm_num [wt, offset, Word, Bool.toNat_false, Bool.toNat_true,
    Fintype.card_fun, add_assoc]

private theorem sum_last_pair (t : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ w : Word (t+2), f (wt w) (offset w)) =
       (∑ u : Word t, f (wt u + 0) (2^t * 0 + 3^0 * offset u)) +
       (∑ u : Word t, f (wt u + 1) (2^t * 1 + 3^1 * offset u)) +
       (∑ u : Word t, f (wt u + 1) (2^t * 2 + 3^1 * offset u)) +
       (∑ u : Word t, f (wt u + 2) (2^t * 5 + 3^2 * offset u)) := by
  rw [word_split t 2 f]
  simp only [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro u _
  exact two_bits (fun k x => f (wt u + k) (2^t * x + 3^k * offset u))

private theorem pair_part (h : ℕ) (z : Res h) (t i j k x : ℕ) :
    (∑ u : Word t, term z i j (wt u + k) (2^t * x + 3^k * offset u)) =
      if k ≤ i then
        ZMod.stdAddChar (z * 3^j * 2^t * (x : Res h)) *
          cyclicFT (sMass t h (i-k) (j+k)) z
      else 0 := by
  by_cases hk : k ≤ i
  · rw [if_pos hk, sMass_ft_term, mul_sum]
    refine sum_congr rfl ?_
    intro u _
    unfold term
    by_cases hw : wt u = i-k
    · rw [if_pos (show wt u + k = i by omega), if_pos hw]
      push_cast
      rw [show z * (3^j * (2^t * (x : Res h) + 3^k * (offset u : Res h))) =
        z * 3^j * 2^t * (x : Res h) + z * (3^(j+k) * (offset u : Res h)) by
          rw [pow_add (3 : Res h) j k]; ring, AddChar.map_add_eq_mul]
    · rw [if_neg (show wt u + k ≠ i by omega), if_neg hw, mul_zero]
  · rw [if_neg hk]
    refine sum_eq_zero ?_
    intro u _
    exact if_neg (show wt u + k ≠ i by omega)

/-- Exact recursion before taking norms. -/
theorem sMass_pair (h : ℕ) (z : Res h) (t i j : ℕ) :
    let b := z * 3^j * 2^t
    cyclicFT (sMass (t+2) h i j) z =
      cyclicFT (sMass t h i j) z +
      (if 1 ≤ i then ZMod.stdAddChar b * (1 + ZMod.stdAddChar b) *
        cyclicFT (sMass t h (i-1) (j+1)) z else 0) +
      (if 2 ≤ i then ZMod.stdAddChar (b * 5) *
        cyclicFT (sMass t h (i-2) (j+2)) z else 0) := by
  dsimp only
  rw [sMass_ft_term, sum_last_pair, pair_part h z t i j 0 0,
    pair_part h z t i j 1 1, pair_part h z t i j 1 2, pair_part h z t i j 2 5]
  simp only [Nat.zero_le, if_true, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    mul_zero, mul_one, AddChar.map_zero_eq_one, one_mul, Nat.sub_zero, Nat.add_zero]
  rw [mul_two (z * 3^j * 2^t), AddChar.map_add_eq_mul]
  split_ifs <;> ring

private theorem pair_triangle (a b c : ℂ) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

theorem coeff_pair (h : ℕ) (z : Res h) (t i j : ℕ) :
    let b := z * 3^j * 2^t
    coeff h z (t+2) i j ≤
      (coeff h z t i j +
        (if 1 ≤ i then ‖(1 : ℂ) + ZMod.stdAddChar b‖ *
          coeff h z t (i-1) (j+1) else 0) +
        (if 2 ≤ i then coeff h z t (i-2) (j+2) else 0)) / 4 := by
  dsimp only
  rw [coeff, sMass_pair, pow_add (2 : ℝ) t 2]
  refine le_trans (div_le_div_of_nonneg_right (pair_triangle _ _ _) (by positivity)) ?_
  split_ifs <;>
    simp only [norm_mul, phase_norm, one_mul, norm_zero, coeff] <;>
    apply le_of_eq <;> field_simp <;> ring

end CollatzUniformPrefixBound
end
