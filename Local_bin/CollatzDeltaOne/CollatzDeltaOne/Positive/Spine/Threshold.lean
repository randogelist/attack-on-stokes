import CollatzDeltaOne.Positive.Spine.Close

/-!
Comparison with the r7 constant. These estimates are symbolic in the
exponents. A uniform small-loss estimate from depth 2^34 + 1 suffices.
-/
namespace CollatzDeltaOne.Positive
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem two_mul_le (l : ℕ) : 2*l ≤ 2^l := by
  induction l with
  | zero => decide
  | succ l ih =>
    rw [pow_succ]
    by_cases h : l = 0
    · subst l; decide
    · omega

private theorem symbolic (q l : ℕ) (hq : 2 ≤ q) :
    99 / 1000 * ((2 * (l:ℝ))^q / 4^(q*l)) ≤
      4 * (1 / (16 * (2:ℝ)^(2*l))) := by
  have hh : (2 * (l:ℝ))^q ≤ (2:ℝ)^(q*l) := by
    rw [Nat.mul_comm q l, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast two_mul_le l) _
  have hu : (2:ℝ)^(2*l) ≤ (2:ℝ)^(q*l) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right l hq)
  have he : (2:ℝ)^(q*l) / 4^(q*l) = 1 / 2^(q*l) := by
    rw [show (4:ℝ) = 2*2 by norm_num, mul_pow]
    field_simp <;> ring
  calc
    _ ≤ 99 / 1000 * ((2:ℝ)^(q*l) / 4^(q*l)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh (by positivity)) (by norm_num)
    _ ≤ 99 / 1000 * (1 / (2:ℝ)^(2*l)) := by
      rw [he]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hu) (by norm_num)
    _ ≤ _ := by field_simp <;> norm_num

def testDepth : ℕ := 2^34+1

theorem lower_le_floorAt : lower ≤ floorAt testDepth :=
  lower_of_mass (symbolic Q L (by unfold Q; norm_num))

/-- This is a sufficient quantitative condition. The qualitative
rate alone supplies no bound on its starting depth or constant. -/
def EarlyTail : Prop := ∃ K : ℝ, 0 ≤ K ∧ K / (testDepth : ℝ) ≤ 1/4 ∧
  ∀ t ≥ testDepth, ∀ y : ℕ, value t y ≤ value (t+1) y + K / ((t:ℝ)+1)^2

theorem cofinal_of_early (h : EarlyTail) : CofinalWeight := by
  obtain ⟨K,hK,hk,hs⟩ := h
  have hw := weight_at (by unfold testDepth; norm_num : 2 ≤ testDepth) hK hk hs
  intro ε he
  apply Eventually.frequently
  filter_upwards [hw] with u hu
  exact (sub_le_self kappa he.le).trans ((symbolic Q L (by unfold Q; norm_num)).trans hu)

theorem explicit_of_early (h : EarlyTail) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY := by
  obtain ⟨K,hK,hk,hs⟩ := h
  obtain ⟨δ,hd,hu,ht⟩ := close_at (by unfold testDepth; norm_num : 2 ≤ testDepth) hK hk hs
  exact ⟨lower_pos, δ, lower_le_floorAt.trans hd, hu, ht⟩

end CollatzDeltaOne.Positive
