import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! Scalar comparison for discounted generator inequalities on a forward
trajectory. A lower bound replaces any assertion about the limit at infinity. -/

noncomputable section
set_option autoImplicit false
open Set

namespace T3Liouville.Converse

/-- Below a fixed level the derivative is bounded above by a strictly
negative constant. A trajectory bounded below can never reach this level. -/
theorem forced_above {y : ℝ → ℝ} {a L c : ℝ}
    (hLa : L ≤ a) (hc : 0 < c)
    (hb : ∀ t : ℝ, 0 ≤ t → L ≤ y t)
    (hd : ∀ t : ℝ, 0 ≤ t → ∃ d : ℝ,
      HasDerivWithinAt y d (Ici 0) t ∧ (y t ≤ a → d ≤ -c))
    (s : ℝ) (hs : 0 ≤ s) : a < y s := by
  apply lt_of_not_ge
  intro hinit
  let k := c / 2
  let T := s + (a - L + 1) / k
  let B : ℝ → ℝ := fun t => a - k * (t - s)
  have hk : 0 < k := half_pos hc
  have hst : s ≤ T :=
    le_add_of_nonneg_right (div_nonneg (add_nonneg (sub_nonneg.mpr hLa) zero_le_one) hk.le)
  have hcont : ContinuousOn y (Icc s T) := by
    intro t ht
    obtain ⟨_, ht', _⟩ := hd t (hs.trans ht.1)
    exact ht'.continuousWithinAt.mono (fun _ hx => hs.trans hx.1)
  have hfence : y T ≤ B T := by
    refine image_le_of_deriv_right_lt_deriv_boundary
      (f' := derivWithin y (Ici 0)) (B := B) (B' := fun _ => -k)
      hcont ?_ ?_ ?_ ?_ ⟨hst, le_rfl⟩
    · intro t ht
      obtain ⟨_, ht', _⟩ := hd t (hs.trans ht.1)
      exact ht'.differentiableWithinAt.hasDerivWithinAt.mono
        (fun _ hx => (hs.trans ht.1).trans hx)
    · simpa only [B, sub_self, mul_zero, sub_zero] using hinit
    · intro t
      simpa only [B, mul_one] using!
        (((hasDerivAt_id' t).sub_const s).const_mul k).const_sub a
    · intro t ht heq
      have h0 := hs.trans ht.1
      obtain ⟨d, ht', hsign⟩ := hd t h0
      have hle : y t ≤ a :=
        heq.trans_le (sub_le_self _ (mul_nonneg hk.le (sub_nonneg.mpr ht.1)))
      rw [ht'.derivWithin ((uniqueDiffOn_Ici 0) t h0)]
      exact (hsign hle).trans_lt (neg_lt_neg (half_lt_self hc))
  have hbelow : B T < L := by
    dsimp only [B, T]
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hk.ne']
    linarith
  exact (not_lt_of_ge (hb T (hs.trans hst))) (hfence.trans_lt hbelow)

end T3Liouville.Converse
end
