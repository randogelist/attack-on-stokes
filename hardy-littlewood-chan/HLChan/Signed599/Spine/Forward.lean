import HLChan.Signed599.Spine.Pruning

/-! The iteration in §§129 and 133. Only the preceding level is used to
pay for the mask error. The number of iterations may depend on the width. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Filter
open scoped Classical

namespace MasterPackage.HardyLittlewood.Signed599

private theorem next_exponent {x a b r v g g' u p z d : ℝ} (hx : 1 ≤ x)
    (ha : 0 < a) (hb : 0 < b) (hr : r ≤ v) (hv : 0 < v)
    (hg : g - d ≤ g') (hg' : 0 ≤ g')
    (hu : u ≤ a * x ^ (g + (r + v)))
    (hm : |z - p| ≤ b * (x ^ (v - d) * u + x ^ (r + v)))
    (hz : z ≤ 2 * x ^ v) :
    p ≤ (2 + b * (a + 1)) * x ^ (g' + 3 * v) := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have h₁ : x ^ (v - d) * u ≤ a * x ^ (g' + 3 * v) := by
    calc
      _ ≤ x ^ (v - d) * (a * x ^ (g + (r + v))) :=
        mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hx'.le _)
      _ = a * x ^ ((v - d) + (g + (r + v))) := by
        rw [Real.rpow_add hx' (v - d) (g + (r + v))]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
        (by linarith only [hg, hr])) ha.le
  have h₂ : x ^ (r + v) ≤ x ^ (g' + 3 * v) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hr, hv, hg'])
  have h₃ : x ^ v ≤ x ^ (g' + 3 * v) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hv, hg'])
  have h₄ := hm.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hb.le)
  linarith only [(neg_le_abs _).trans h₄, hz, h₃]

theorem projectedHits_of_success {s i : ℕ} (a : Inputs)
    (hl : Level s) (hi : 0 < i) (hs : Success i) : ProjectedHits (s + 1) i := by
  obtain ⟨A, hA, hu⟩ := a.rows s hl i hi (nu i) (nu_pos i)
  obtain ⟨B, hB, hm⟩ := a.masks i hi (nu i) (nu_pos i)
  refine ⟨2 + B * (A + 1), by positivity, ?_⟩
  apply hits_mono (a.pruning.sample hi hs)
  filter_upwards [hu, hm] with N hf hmask
  intro hz
  have hx : 1 ≤ (lengthX i N : ℝ) := by
    exact_mod_cast (show 1 ≤ lengthX i N from lengthX_pos i N)
  exact next_exponent hx hA hB (rho_lt_nu i).le (nu_pos i)
    (ceiling_step s (theta_pos i)) (ceiling_nonneg _ _) hf hmask hz

theorem all_levels (a : Inputs) (h : Statement) : ∀ s : ℕ, Level s := by
  intro s
  induction s with
  | zero =>
    intro hzero
    exact (Nat.lt_irrefl _ hzero).elim
  | succ s ih =>
    apply a.recovery (s + 1) (Nat.succ_pos s)
    exact dense_mono (dense_of_thick h) fun _ hi hs => projectedHits_of_success a ih hi hs

theorem fixedBox_zero (a : Inputs) (h : Statement)
    (k : ℕ) (hk : 2 ≤ k) (m j : ℕ) (hj : 0 < j) (hm : j ≤ m) :
    FixedBox k m j 0 := by
  have hm' : 0 < m := hj.trans_le hm
  obtain ⟨s, hs, he⟩ := ceiling_zero (show 0 < (j : ℝ) / m by positivity)
  have hc := all_levels a h s hs k hk m j hj hm
  rwa [he] at hc

theorem chan_of_statement (a : Inputs) (h : Statement) : CX_CHAN_MS :=
  chan_of_mesh (fixedBox_zero a h)

end MasterPackage.HardyLittlewood.Signed599
end
