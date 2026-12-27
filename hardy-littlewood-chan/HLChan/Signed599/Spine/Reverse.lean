import HLChan.Signed599.Spine.Forward

/-! The converse uses the margin between rho and nu at each fixed index.
It does not require the projected-order recovery step. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Filter MasterPackage.HardyLittlewood.ChanEndpoints
open scoped Classical

namespace MasterPackage.HardyLittlewood.Signed599

theorem levels_of_chan (h : CX_CHAN_MS) (s : ℕ) : Level s := by
  intro _ k hk m j hj hm ε he
  have hd : 0 < m := hj.trans_le hm
  obtain ⟨C, hC, hbound⟩ := chan_iff_controlled.mp h k hk ε he
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1 : ℕ)] with x hx hx1
  let B := ceilRoot m (x ^ j)
  have hlo : 1 ≤ B := by
    have hpos : 0 < x ^ j := pow_pos hx1 j
    unfold B ceilRoot
    rw [if_neg hpos.ne']
    omega
  have hhi : B ≤ x := (ceilRoot_le_iff hd (x ^ j) x).mpr (Nat.pow_le_pow_right hx1 hm)
  have hx' : 1 ≤ (x : ℝ) := by exact_mod_cast hx1
  have hex : 1 + ε ≤ 1 + (ceilingAt s ((j : ℝ) / m) + ε) :=
    by linarith only [ceiling_nonneg s ((j : ℝ) / m)]
  exact (hx B hlo hhi).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx' hex) hC.le)
    (pow_nonneg (Nat.cast_nonneg B) _))

theorem raw_cost (rows : ∀ s : ℕ, Level s → AllRows s)
    (h : CX_CHAN_MS) : Cost rawEnergy := by
  intro i hi ε he
  obtain ⟨s, _, hs⟩ := ceiling_zero (theta_pos i)
  obtain ⟨C, hC, hb⟩ := rows s (levels_of_chan h s) i hi ε he
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with N hN
  have hn : (0 : ℝ) ≤ rawEnergy i N := by exact_mod_cast rawEnergy_nonneg i N
  rw [hs, zero_add] at hN
  rw [abs_of_nonneg hn]
  exact hN

private theorem abs_estimate {x a b r e t d u p z : ℝ} (hx : 1 ≤ x)
    (_ha : 0 < a) (hb : 0 < b) (ht : t ≤ e) (hd : t ≤ d)
    (hu : |u| ≤ a * x ^ (r + e))
    (hm : |z - p| ≤ b * (x ^ (t - d) * u + x ^ (r + t)))
    (hp : 0 ≤ p) (hpu : p ≤ u) :
    |z| ≤ (b * (a + 1) + a) * x ^ (r + e) := by
  have hu' := (le_abs_self _).trans hu
  have ht' : x ^ (t - d) * u ≤ a * x ^ (r + e) :=
    (mul_le_of_le_one_left (hp.trans hpu)
      (Real.rpow_le_one_of_one_le_of_nonpos hx (sub_nonpos.mpr hd))).trans hu'
  have he' : x ^ (r + t) ≤ x ^ (r + e) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith only [ht])
  have hg := hm.trans (mul_le_mul_of_nonneg_left (add_le_add ht' he') hb.le)
  calc
    |z| = |z - p + p| := by rw [sub_add_cancel]
    _ ≤ |z - p| + |p| := abs_add_le _ _
    _ ≤ b * (a * x ^ (r + e) + x ^ (r + e)) + a * x ^ (r + e) :=
      add_le_add hg (by rw [abs_of_nonneg hp]; exact hpu.trans hu')
    _ = _ := by ring

theorem signed_cost (masks : Mask549) (rows : ∀ s : ℕ, Level s → AllRows s)
    (h : CX_CHAN_MS) : Cost V565 := by
  intro i hi ε he
  let t := min ε (step (theta i))
  have ht : 0 < t := lt_min he (step_pos (theta_pos i))
  obtain ⟨A, hA, hu⟩ := raw_cost rows h i hi ε he
  obtain ⟨B, hB, hm⟩ := masks i hi t ht
  refine ⟨B * (A + 1) + A, by positivity, ?_⟩
  filter_upwards [hu, hm] with N hf hmask
  have hx : 1 ≤ (lengthX i N : ℝ) := by
    exact_mod_cast (show 1 ≤ lengthX i N from lengthX_pos i N)
  have hp : (0 : ℝ) ≤ projected i N := by exact_mod_cast projected_nonneg i N
  have hpu : (projected i N : ℝ) ≤ (rawEnergy i N : ℝ) := by
    exact_mod_cast projected_le_rawEnergy i N
  exact abs_estimate hx hA hB (min_le_left _ _) (min_le_right _ _) hf hmask hp hpu

theorem statement_of_all_samples
    (h : ∀ i : ℕ, 0 < i → ∀ᶠ N : ℕ in atTop, Pass i (lengthX i N) (V599 i N)) :
    Statement := by
  intro L _
  refine ⟨1, le_rfl, ?_⟩
  intro j _
  apply success_of_eventually
  exact (h (1 + j) (by omega)).mono fun N hn => (pass_iff _ _ _).mp hn

end MasterPackage.HardyLittlewood.Signed599
end
