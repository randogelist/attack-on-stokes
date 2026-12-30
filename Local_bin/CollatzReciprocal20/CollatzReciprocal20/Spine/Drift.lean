import CollatzReciprocal20.Spine.Split

/- A deterministic maximum principle with a logarithmic barrier. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace CollatzRS20
open Finset
open scoped Classical

noncomputable def mass (j X : ℕ) : ℝ :=
  (precision j : ℝ) * (survivors j X).card / X

theorem mass_times {j x : ℕ} (hx : 0 < x) :
    mass j x * (x : ℝ) = (precision j : ℝ) * (survivors j x).card :=
  div_mul_cancel₀ _ (by positivity)

theorem mass_bounds (j x : ℕ) : 0 ≤ mass j x ∧ mass j x ≤ (precision j : ℝ) := by
  have hc : (survivors j x).card ≤ x := by
    simpa [survivors, Nat.card_Icc] using
      (card_le_card (filter_subset (ConditionalClosure.OrbitTail (threshold j)) (Icc 1 x)))
  by_cases hx : x = 0
  · simp [hx, mass]
  unfold mass
  refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < (x : ℝ))).mpr ?_⟩
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)

def AtScale (j : ℕ) : Prop :=
  ∀ Y ≥ lowCut j, ∀ g : ℕ → Prop,
    3 * precision j * (two (sample j Y g)).card ≤
      precision j * (sample j Y g).card + Y

private theorem cutoff_two (j : ℕ) : 2 ≤ lowCut j := by
  have h : 0 < (2 : ℕ)^j := by positivity
  simpa only [lowCut, pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (show 1 ≤ 2^j from h)

private theorem scaled_split {j X : ℕ} (hj : 64 ≤ j) (hm : AtScale j)
    (hx : lowCut j ≤ X) :
    3 * precision j * (survivors j X).card ≤
      3 * precision j * (survivors j (left X)).card +
      precision j * (survivors j (right X)).card + 2 * right X := by
  have hr : lowCut j ≤ right X := by unfold right; omega
  have h := survivors_balance hj hr (hm _ hr)
  have he := Nat.mul_le_mul_left (3*precision j) (split_survivors j X)
  rw [Nat.mul_add] at he
  omega

theorem scaled_recurrence {j X : ℕ} (hj : 64 ≤ j) (hm : AtScale j)
    (hx : lowCut j ≤ X) :
    2 * mass j X ≤ mass j (left X) + mass j (right X) + 4 := by
  have h2 := (cutoff_two j).trans hx
  have hx0 : 0 < X := by omega
  have hl0 : 0 < left X := by unfold left; omega
  have hr0 : 0 < right X := by unfold right; omega
  have hl : 2 * (left X : ℝ) ≤ X := by
    exact_mod_cast (show 2 * left X ≤ X by unfold left; omega)
  have hr : 2 * (right X : ℝ) ≤ 3 * X + 1 := by
    exact_mod_cast (show 2 * right X ≤ 3 * X + 1 by unfold right; omega)
  have hr' : (right X : ℝ) ≤ 2 * X := by
    exact_mod_cast (show right X ≤ 2 * X by unfold right; omega)
  have hd : (precision j : ℝ) ≤ X := by exact_mod_cast precision_le hj hx
  have he : 3 * (precision j : ℝ) * (survivors j X).card ≤
      3 * (precision j : ℝ) * (survivors j (left X)).card +
      (precision j : ℝ) * (survivors j (right X)).card + 2 * (right X : ℝ) := by
    exact_mod_cast scaled_split hj hm hx
  have hL := mul_le_mul_of_nonneg_left hl (mass_bounds j (left X)).1
  have hR := mul_le_mul_of_nonneg_left hr (mass_bounds j (right X)).1
  have hD := (mass_bounds j (right X)).2.trans hd
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < X by positivity)
  linarith only [he, hL, hR, hD, hr', mass_times (j:=j) hx0,
      mass_times (j:=j) hl0, mass_times (j:=j) hr0, (show (0:ℝ) ≤ X by positivity)]

theorem log_drift {X : ℕ} (hx : 2 ≤ X) :
    Real.log (left X) + Real.log (right X) ≤ 2 * Real.log X - 1/8 := by
  have hl : 0 < left X := by unfold left; omega
  have hr : 0 < right X := by unfold right; omega
  have hX : (2 : ℝ) ≤ X := by exact_mod_cast hx
  have hp : (0 : ℝ) < X := by linarith
  have hL : 2 * (left X : ℝ) ≤ X := by
    exact_mod_cast (show 2 * left X ≤ X by unfold left; omega)
  have hR : 2 * (right X : ℝ) ≤ 3 * X + 1 := by
    exact_mod_cast (show 2 * right X ≤ 3 * X + 1 by unfold right; omega)
  have hh : (left X : ℝ) * right X ≤ 7/8 * ((X : ℝ) * X) := by
    have hu := mul_le_mul hL hR (by positivity) hp.le
    nlinarith
  have hz := Real.log_le_log (by positivity) hh
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul hp.ne' hp.ne'] at hz
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7/8)]

private theorem log_nat_nonneg (x : ℕ) : 0 ≤ Real.log (x : ℝ) := by
  by_cases hx : x = 0
  · simp [hx]
  exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))

/-- After subtracting 64 log X each large-scale averaging step
    lowers the uniform upper bound by at least one unit. -/
theorem barrier {j : ℕ} (hj : 64 ≤ j) (hm : AtScale j)
    {C : ℝ} (hc : 0 ≤ C) (hsmall : ∀ X < lowCut j, mass j X ≤ C)
    (X : ℕ) : mass j X ≤ C + 64 * Real.log (X : ℝ) := by
  let score (x : ℕ) := mass j x - 64 * Real.log (x : ℝ)
  have aux (n : ℕ) (x : ℕ) :
      score x ≤ C + max 0 ((precision j : ℝ) - n) := by
    induction n generalizing x with
    | zero =>
      have h := (mass_bounds j x).2
      have hl := log_nat_nonneg x
      simp only [score, Nat.cast_zero, sub_zero, max_eq_right (Nat.cast_nonneg _)]
      linarith
    | succ n ih =>
      by_cases hx : x < lowCut j
      · have hb := hsmall x hx
        have hl := log_nat_nonneg x
        dsimp only [score]
        exact le_trans (by linarith : mass j x - 64 * Real.log x ≤ C)
          (le_add_of_nonneg_right (le_max_left _ _))
      have hX := le_of_not_gt hx
      have hr := scaled_recurrence hj hm hX
      have hd := log_drift ((cutoff_two j).trans hX)
      have hi := ih (left x)
      have hk := ih (right x)
      have ht : max 0 ((precision j : ℝ) - n) ≤
          max 0 ((precision j : ℝ) - (↑(n+1 : ℕ) : ℝ)) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]
        exact max_le (by linarith [le_max_left (0:ℝ) ((precision j : ℝ) - (n+1))])
          (by linarith [le_max_right (0:ℝ) ((precision j : ℝ) - (n+1))])
      dsimp only [score] at hi hk ⊢
      linarith only [hi, hk, hr, hd, ht]
  have h := aux (precision j) X
  simp only [score, sub_self, max_self, add_zero] at h
  linarith

end CollatzRS20
