import ForwardTPC.RemainderGap.Spine.Criterion

/-!
# Large-divisor saving and weighted twin mass

The exact small-divisor term is paired with the same cutoff throughout.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

/-- The gap below the actual small-divisor term uses neither an Euler
product nor an asymptotic formula. Both sides use the same cutoff X. -/
def CofinalSmallExcess : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    R X + δ * (X : ℝ) ≤ smallMain X

def CofinalWeightedTwins : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    δ * (X : ℝ) ≤ twinMass X

theorem proper_power_mass_nonneg (X : ℕ) : 0 ≤ powers X := by
  unfold powers
  refine Finset.sum_nonneg fun p hp => ?_
  have h3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  exact mul_nonneg (Real.log_nonneg hp1) ArithmeticFunction.vonMangoldt_nonneg

theorem smallExcess_iff_weightedTwins : CofinalSmallExcess ↔ CofinalWeightedTwins := by
  constructor
  · rintro ⟨δ,hd,hcut⟩
    have he : 0 < δ/3 := by positivity
    obtain ⟨M,hM⟩ := eventually_atTop.1
      ((weight_small (δ/3) he).and (powers_small (δ/3) he))
    refine ⟨δ/3,he,?_⟩
    intro N
    obtain ⟨X,hX,hb⟩ := hcut (max N M)
    obtain ⟨hN,hm⟩ := max_le_iff.mp hX
    obtain ⟨hw,hp⟩ := hM X hm
    refine ⟨X,hN,?_⟩
    linarith only [hb,(abs_le.mp hw).2,hp,mass_partition X,mass_split X]
  · rintro ⟨δ,hd,hcut⟩
    obtain ⟨M,hM⟩ := eventually_atTop.1 (weight_small (δ/2) (half_pos hd))
    refine ⟨δ/2,half_pos hd,?_⟩
    intro N
    obtain ⟨X,hX,hb⟩ := hcut (max N M)
    obtain ⟨hN,hm⟩ := max_le_iff.mp hX
    refine ⟨X,hN,?_⟩
    linarith only [hb,(abs_le.mp (hM X hm)).1,proper_power_mass_nonneg X,
      mass_partition X,mass_split X]

/-- An estimate at all large X is enough. An isolated sequence with
a large smallMain value might miss the cutoffs witnessing the gap. -/
def SmallMainApprox : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    |smallMain X - twinSeries * (X : ℝ)| ≤ ε * (X : ℝ)

/-- The totient coefficient limit and the mean progression estimate suffice
at every large cutoff. Neither input uses the shifted large-divisor sum. -/
theorem smallMain_approx_of_coeff_mean
    (hc : Tendsto mainCoeff atTop (𝓝 twinSeries)) (hm : MeanAP) : SmallMainApprox := by
  intro ε he
  have hh := half_pos he
  filter_upwards [(tendsto_order.1 hc).1 (twinSeries - ε/2) (sub_lt_self _ hh),
    (tendsto_order.1 hc).2 (twinSeries + ε/2) (lt_add_of_pos_right _ hh),
    bv_small hm (ε/2) hh] with X hlo hhi hb
  have hx : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hl := mul_le_mul_of_nonneg_right hlo.le hx
  have hu := mul_le_mul_of_nonneg_right hhi.le hx
  obtain ⟨hl',hu'⟩ := abs_le.mp ((smallMain_discrepancy X).trans hb)
  exact abs_le.mpr ⟨by linarith only [hl,hl'], by linarith only [hu,hu']⟩

theorem remainderGap_iff_smallExcess (ha : SmallMainApprox) :
    RemainderGap ↔ CofinalSmallExcess := by
  rw [remainderGap_iff_saving]
  constructor
  · rintro ⟨δ,hd,hcut⟩
    obtain ⟨M,hM⟩ := eventually_atTop.1 (ha (δ/2) (half_pos hd))
    refine ⟨δ/2,half_pos hd,?_⟩
    intro N
    obtain ⟨X,hX,hb⟩ := hcut (max N M)
    obtain ⟨hN,hm⟩ := max_le_iff.mp hX
    refine ⟨X,hN,?_⟩
    linarith only [hb,(abs_le.mp (hM X hm)).1]
  · rintro ⟨δ,hd,hcut⟩
    obtain ⟨M,hM⟩ := eventually_atTop.1 (ha (δ/2) (half_pos hd))
    refine ⟨δ/2,half_pos hd,?_⟩
    intro N
    obtain ⟨X,hX,hb⟩ := hcut (max N M)
    obtain ⟨hN,hm⟩ := max_le_iff.mp hX
    refine ⟨X,hN,?_⟩
    linarith only [hb,(abs_le.mp (hM X hm)).2]

theorem remainderGap_iff_weightedTwins (ha : SmallMainApprox) :
    RemainderGap ↔ CofinalWeightedTwins :=
  (remainderGap_iff_smallExcess ha).trans smallExcess_iff_weightedTwins

/-- This conclusion needs no RH or CX once the two sums have a direct gap. -/
theorem tpc_of_smallExcess (h : CofinalSmallExcess) : AttackOnTPC.TwinPrimeConjecture :=
  tpc_of_twinMass_cofinal (smallExcess_iff_weightedTwins.mp h)

/-- The principal conjecture remains an explicit input to the implication. -/
theorem tpc_of_rhRemainderGap (h : RHRemainderGap) (ha : SmallMainApprox)
    (hrh : _root_.RiemannHypothesis) : AttackOnTPC.TwinPrimeConjecture :=
  tpc_of_smallExcess ((remainderGap_iff_smallExcess ha).mp (h hrh))

theorem tpc_of_rhRemainderGap_of_coeff_mean (h : RHRemainderGap)
    (hc : Tendsto mainCoeff atTop (𝓝 twinSeries)) (hm : MeanAP)
    (hrh : _root_.RiemannHypothesis) : AttackOnTPC.TwinPrimeConjecture :=
  tpc_of_rhRemainderGap h (smallMain_approx_of_coeff_mean hc hm) hrh

end AttackOnTPC.RHTPC
end
