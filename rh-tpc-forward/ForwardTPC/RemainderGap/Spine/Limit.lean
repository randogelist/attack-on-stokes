import ForwardTPC.RemainderGap.Spine.Harmonic

/-!
# Excluding the only limiting obstruction
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

private theorem shifted_mass_nonneg (X : ℕ) : 0 ≤ mass X := by
  refine Finset.sum_nonneg fun p hp => ?_
  have h3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  exact mul_nonneg (Real.log_nonneg hp1) ArithmeticFunction.vonMangoldt_nonneg

/-- The upper side of convergence holds for free once the small sum is
calibrated. Only nonnegative shifted mass and the harmonic error enter. -/
theorem normalizedR_eventually_lt (ha : SmallMainApprox) {b : ℝ}
    (hb : twinSeries < b) : ∀ᶠ X : ℕ in atTop, R X / (X:ℝ) < b := by
  have he : 0 < (b - twinSeries)/3 := div_pos (sub_pos.mpr hb) (by norm_num)
  filter_upwards [ha _ he, weight_small _ he, eventually_ge_atTop (1:ℕ)] with X hs hw hX
  have hx : (0:ℝ) < X := Nat.cast_pos.mpr hX
  apply (div_lt_iff₀ hx).mpr
  linarith only [(abs_le.mp hs).2, (abs_le.mp hw).1, shifted_mass_nonneg X,
    mass_split X, mul_lt_mul_of_pos_right hb hx]

/-- With the classical main term the only obstruction is convergence
to the singular series itself. No limit at any different value is required. -/
theorem remainderGap_iff_not_tendsto (ha : SmallMainApprox) :
    RemainderGap ↔ ¬ Tendsto (fun X : ℕ => R X / (X:ℝ)) atTop (𝓝 twinSeries) := by
  rw [remainderGap_iff_saving]
  constructor
  · rintro ⟨δ,hd,hcut⟩ hlim
    obtain ⟨M,hM⟩ := eventually_atTop.1
      ((tendsto_order.1 hlim).1 _ (sub_lt_self twinSeries hd))
    obtain ⟨X,hX,hb⟩ := hcut (max M 1)
    obtain ⟨hm,h1⟩ := max_le_iff.mp hX
    exact (hM X hm).not_ge ((div_le_iff₀ (Nat.cast_pos.mpr h1 : (0:ℝ) < X)).mpr hb)
  · intro hn
    by_contra hf
    apply hn
    refine tendsto_order.2 ⟨?_,fun b hb => normalizedR_eventually_lt ha hb⟩
    intro b hb
    by_contra hlate
    apply hf
    refine ⟨twinSeries-b,sub_pos.mpr hb,?_⟩
    intro N
    by_contra hncut
    apply hlate
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1:ℕ)] with X hN h1
    apply (lt_div_iff₀ (Nat.cast_pos.mpr h1 : (0:ℝ) < X)).mpr
    exact lt_of_not_ge fun h => hncut ⟨X,hN,by rwa [sub_sub_cancel]⟩

/-- The arithmetic comparison can equally be tested against zero.
This version needs no information on the asymptotic small term. -/
def rationalDefect (X : ℕ) : ℚ := (refinedSmallMain X - rationalR X) / (X:ℚ)

theorem exactHarmonicGap_iff_not_tendsto :
    ExactHarmonicGap ↔ ¬ Tendsto (fun X => (rationalDefect X : ℝ)) atTop (𝓝 0) := by
  have heq (X : ℕ) : (rationalDefect X : ℝ) =
      ((refinedSmallMain X : ℝ) - R X) / (X:ℝ) := by
    simp only [rationalDefect, Rat.cast_div, Rat.cast_sub, cast_rationalR, Rat.cast_natCast]
  rw [show (fun X => (rationalDefect X : ℝ)) =
    (fun X => ((refinedSmallMain X : ℝ) - R X) / (X:ℝ)) from funext heq]
  constructor
  · rintro ⟨m,hcut⟩ hlim
    have hp : (0:ℝ) < 1 / ((m:ℝ)+1) := by positivity
    obtain ⟨M,hM⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 _ hp)
    obtain ⟨X,hX,hb⟩ := hcut (max M 1)
    obtain ⟨hm,h1⟩ := max_le_iff.mp hX
    have hu := (div_lt_iff₀ (Nat.cast_pos.mpr h1 : (0:ℝ) < X)).mp (hM X hm)
    rw [← Rat.cast_le (K := ℝ)] at hb
    simp only [Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_one, cast_rationalR] at hb
    rw [mul_comm (1 / ((m : ℝ) + 1)) (X : ℝ), ← mul_div_assoc, mul_one] at hu
    linarith only [hu,hb]
  · intro hn
    by_contra hf
    have hc : ¬ CofinalSmallExcess := fun h => hf (exactHarmonicGap_iff.mpr h)
    apply hn
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have ht := half_pos he
    have hsmall : ∃ M : ℕ, ∀ X : ℕ, M ≤ X → smallMain X < R X + ε/2 * (X:ℝ) := by
      by_contra! h
      exact hc ⟨ε/2,ht,h⟩
    obtain ⟨M,hM⟩ := hsmall
    obtain ⟨L,hL⟩ := exists_nat_gt (2 / (ε/2))
    filter_upwards [eventually_ge_atTop M, eventually_ge_atTop L, weight_small _ ht,
      eventually_ge_atTop (1:ℕ)] with X hm hl hw h1
    have hx : (0:ℝ) < X := Nat.cast_pos.mpr h1
    have herr := abs_le.mp (refinedSmallMain_error X)
    have h2 := (div_lt_iff₀ ht).mp (hL.trans_le (Nat.cast_le.mpr hl))
    rw [Real.dist_eq, sub_zero, abs_lt]
    refine ⟨(lt_div_iff₀ hx).mpr ?_, (div_lt_iff₀ hx).mpr ?_⟩
    · linarith only [h2,herr.1,(abs_le.mp hw).1,shifted_mass_nonneg X,mass_split X]
    · linarith only [h2,herr.2,hM X hm]

theorem rhToTPC_of_nonvanishing
    (h : _root_.RiemannHypothesis →
      ¬ Tendsto (fun X => (rationalDefect X : ℝ)) atTop (𝓝 0)) :
    _root_.RiemannHypothesis → AttackOnTPC.TwinPrimeConjecture :=
  fun hrh => tpc_of_exactHarmonicGap (exactHarmonicGap_iff_not_tendsto.mpr (h hrh))

end AttackOnTPC.RHTPC
end
