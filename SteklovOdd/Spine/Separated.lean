import Spine.FirstCost
import Spine.BlockEstimate
import Spine.FiniteExcess

/-! No amplitude restriction is needed when the remainder carries little
unweighted mass relative to its frequency-weighted energy. -/

namespace SteklovOdd

open Set

noncomputable def tailAllowance (t : ℝ) : ℝ :=
  (oddCosRecip t - cosineFraction t) / (1 - cosineFraction t)

theorem tailAllowance_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    tailAllowance t ∈ Ioc (0 : ℝ) 1 := by
  have hp := sub_pos.mpr (cosineFraction_bounds ht).2
  exact ⟨div_pos (sub_pos.mpr (cosineFraction_lt ht)) hp,
    (div_le_one hp).mpr (sub_le_sub (oddCosRecip_bounds ht).2 le_rfl)⟩

theorem blockRate_allowance {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    blockRate (cosineFraction t) (tailAllowance t) = oddCosRecip t := by
  rw [blockRate, tailAllowance, mul_div_cancel₀ _ (sub_pos.mpr (cosineFraction_bounds ht).2).ne']
  ring

def LightRemainder (t : ℝ) (v : ℕ → ℝ) (N : ℕ) : Prop :=
  halfNormSq (afterModes v 1) N ≤ tailAllowance t * halfCost (afterModes v 1) N

theorem lightRemainder_excess {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (v : ℕ → ℝ) {N : ℕ}
    (hn : 1 ≤ N) (hs : LightRemainder t v N) :
    ∃ q : ℝ, 0 ≤ q ∧ excessCost (halfSeries v N) t 0 q ≤ oddCosRecip t * halfCost v N := by
  have ha := (cosineFraction_bounds ht).1
  obtain ⟨hp,hu⟩ := tailAllowance_mem ht
  have h := excessCost_blocks v hn ha hp hu (first_excess_exact v ht).le hs
  rw [blockRate_allowance ht] at h
  exact ⟨_, mul_nonneg (blockFactor_nonneg ha hp hu) (sq_nonneg _), h⟩

theorem lightRemainder_of_support {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (v : ℕ → ℝ) (N : ℕ)
    (hs : ∀ i ∈ Finset.range N, 0 < i → v i ≠ 0 →
      1 ≤ tailAllowance t * ((i+1 : ℕ) : ℝ)) : LightRemainder t v N := by
  unfold LightRemainder halfNormSq halfCost
  rw [mul_left_comm (tailAllowance t), Finset.mul_sum (a := tailAllowance t)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) Real.pi_div_two_pos.le
  intro i hi
  by_cases h : i = 0
  · simp [afterModes, h]
  by_cases he : v i = 0
  · simp [afterModes, he]
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) (hs i hi (Nat.pos_of_ne_zero h) he)

theorem tailAllowance_lower {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (firstCoupling t)^2 / 3 ≤ tailAllowance t := by
  have hc := cosineFraction_bounds ht
  apply (le_div_iff₀ (sub_pos.mpr hc.2)).mpr
  exact (mul_le_of_le_one_right (div_nonneg (sq_nonneg _) (by norm_num))
    (sub_le_self 1 hc.1.le)).trans (by linarith only [cosineFraction_gain ht])

theorem finiteExcess_of_light {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (v : ℕ → ℝ) {N : ℕ}
    (hn : 1 ≤ N) (hs : LightRemainder t v N) (ε : ℚ) (hε : 0 < ε) :
    ∃ (d q : ℚ) (n M : ℕ) (b : Fin M → ℚ), 0 ≤ q ∧ 0 < n ∧
      0 < matrixEnergy (fun i => (b i : ℝ)) ∧
      sampledExcess v N t d q n <
        matrixRatio t (fun i => (b i : ℝ)) * halfCost v N + ε := by
  obtain ⟨q,hq,he⟩ := lightRemainder_excess ht v hn hs
  exact exists_finite_excess ht v N (excess_approx v N hq he) ε hε

end SteklovOdd
