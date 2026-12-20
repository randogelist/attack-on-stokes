import ForwardTPC.RemainderGap.Spine.Rational
import ForwardTPC.RemainderGap.Spine.Transfer
import Mathlib.Data.Nat.Log

/-!
# Reduction to powers of two under the full small-divisor estimate
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

/-- The same rational test at powers of two, with one fixed margin. -/
def DyadicRemainderSaving : Prop :=
  ∃ m : ℕ, ∀ N : ℕ, ∃ j : ℕ, N ≤ 2^j ∧
    rationalR (2^j) ≤
      (rationalTwinFactor (2^j) - 1 / ((m : ℚ) + 1)) * ((2^j : ℕ) : ℚ)

private theorem dyadic_cover {X : ℕ} (hX : 1 ≤ X) :
    ∃ j : ℕ, X ≤ 2^j ∧ 2^j ≤ 2*X := by
  refine ⟨Nat.log 2 X + 1, (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le, ?_⟩
  rw [pow_succ, Nat.mul_comm (2 ^ Nat.log 2 X) 2]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega : X ≠ 0))

private theorem dyadic_twinMass_mono {X Y : ℕ} (hXY : X ≤ Y) :
    twinMass X ≤ twinMass Y := by
  unfold twinMass
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    simp only [starts, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨⟨hp.1.1.1,hp.1.1.2.trans hXY⟩,hp.1.2⟩,hp.2⟩
  · intro p hp _
    have h3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    exact mul_nonneg (Real.log_nonneg hp1) ArithmeticFunction.vonMangoldt_nonneg

/-- Convert a linear mass bound at the chosen cutoff itself into a finite
product saving. Each of the three approximation errors costs ε/4. -/
private theorem dyadic_mass_transfer (ha : SmallMainApprox) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ Y : ℕ in atTop, ε * (Y : ℝ) ≤ twinMass Y →
      R Y ≤ (twinFactor Y - ε/4) * (Y : ℝ) := by
  have h4 : 0 < ε/4 := by positivity
  filter_upwards [ha (ε/4) h4, weight_small (ε/4) h4,
    (tendsto_order.1 twinSeries_limit).1 (twinSeries - ε/4) (sub_lt_self _ h4)]
    with Y hs hw hf
  intro hm
  have hfac := mul_le_mul_of_nonneg_right hf.le (Nat.cast_nonneg (α := ℝ) Y)
  linarith only [hm, hfac, (abs_le.mp hs).2, (abs_le.mp hw).1,
    proper_power_mass_nonneg Y, mass_split Y, mass_partition Y]

/-- No regularity of R between adjacent cutoffs is assumed. The monotone
quantity transported to the next power of two is the weighted twin mass. -/
theorem dyadic_iff_gap (ha : SmallMainApprox) :
    DyadicRemainderSaving ↔ RemainderGap := by
  constructor
  · rintro ⟨m,hcut⟩
    apply remainderGap_iff_saving.mpr
    apply saving_iff_finite.mpr
    apply finite_iff_rational.mpr
    refine ⟨m,?_⟩
    intro N
    obtain ⟨j,hj,hb⟩ := hcut N
    exact ⟨2^j,hj,hb⟩
  · intro hg
    obtain ⟨δ,hd,hcut⟩ := (remainderGap_iff_weightedTwins ha).mp hg
    obtain ⟨M,hM⟩ := eventually_atTop.1 (dyadic_mass_transfer ha (half_pos hd))
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt (show 0 < (δ/2)/4 by positivity)
    refine ⟨m,?_⟩
    intro N
    obtain ⟨X,hX,hb⟩ := hcut (max (max N M) 1)
    obtain ⟨hnm,h1⟩ := max_le_iff.mp hX
    obtain ⟨hn,hMX⟩ := max_le_iff.mp hnm
    obtain ⟨j,hlo,hhi⟩ := dyadic_cover h1
    refine ⟨j,hn.trans hlo,(finite_test_iff_rational m (2^j)).mp ?_⟩
    have h₂ : ((2^j : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hhi
    have hmass : δ/2 * ((2^j : ℕ) : ℝ) ≤ twinMass (2^j) := by
      have hmove := hb.trans (dyadic_twinMass_mono hlo)
      linarith only [hmove, mul_le_mul_of_nonneg_left h₂ hd.le]
    exact (hM (2^j) (hMX.trans hlo) hmass).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hm.le _) (Nat.cast_nonneg _))

end AttackOnTPC.RHTPC
end
