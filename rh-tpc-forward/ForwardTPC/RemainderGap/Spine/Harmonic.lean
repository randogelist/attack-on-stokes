import ForwardTPC.RemainderGap.Spine.Rational
import ForwardTPC.RemainderGap.Spine.Transfer

/-!
# A finite rational test against the actual small-divisor term
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

/-- Both harmonic cutoffs are integral. The lower cutoff depends only on X. -/
def refinedWeight (X d : ℕ) : ℚ :=
  harmonic ((X+2)^4 * d) - harmonic ((X+2)^4)

theorem refinedWeight_bounds (X : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    0 ≤ (refinedWeight X d : ℝ) ∧ (refinedWeight X d : ℝ) ≤ Real.log d ∧
      Real.log d - (refinedWeight X d : ℝ) ≤ (((X : ℝ) + 2)^4)⁻¹ := by
  let M := (X+2)^4
  have hm : 0 < M := by unfold M; positivity
  have hmd : M ≤ M*d := Nat.le_mul_of_pos_right _ hd
  have hw : (refinedWeight X d : ℝ) = H (M*d) - H M := by
    rw [refinedWeight, Rat.cast_sub, H_eq, H_eq]
  obtain ⟨hl,hu⟩ := logWeight_bounds hm hmd
  have he : Real.log (M*d : ℕ) - Real.log M = Real.log d := by
    have hm' : (0 : ℝ) < M := Nat.cast_pos.mpr hm
    have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    rw [Nat.cast_mul, Real.log_mul hm'.ne' hd'.ne']
    ring
  rw [he] at hl hu
  rw [hw]
  refine ⟨sub_nonneg.mpr (divisor_H_mono hmd), hl, hu.trans ?_⟩
  have hcast : (M : ℝ) = ((X : ℝ) + 2)^4 := by
    unfold M
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_two]
  rw [← hcast]
  exact sub_le_self _ (by positivity)

private theorem refined_log_le (X : ℕ) {d : ℕ} (hd : 1 ≤ d) (hdX : d ≤ X + 2) :
    Real.log d ≤ (X : ℝ) + 2 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hx : (d : ℝ) ≤ (X : ℝ) + 2 := by exact_mod_cast hdX
  exact (Real.log_le_sub_one_of_pos hd').trans ((sub_le_self _ zero_le_one).trans hx)

theorem refinedWeight_prod_error (X : ℕ) {p d : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d)
    (hpX : p ≤ X + 2) (hdX : d ≤ X + 2) :
    |(↑(refinedWeight X p) : ℝ) * ↑(refinedWeight X d) - Real.log p * Real.log d| ≤
      2 * ((X : ℝ) + 2) / ((X : ℝ) + 2)^4 := by
  obtain ⟨hp0,hpl,hpe⟩ := refinedWeight_bounds X hp
  obtain ⟨hd0,hdl,hde⟩ := refinedWeight_bounds X hd
  have hle := mul_le_mul hpl hdl hd0 (hp0.trans hpl)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  calc
    _ = (Real.log p - (refinedWeight X p : ℝ)) * Real.log d +
        (refinedWeight X p : ℝ) * (Real.log d - (refinedWeight X d : ℝ)) := by ring
    _ ≤ (((X : ℝ) + 2)^4)⁻¹ * ((X : ℝ) + 2) +
        ((X : ℝ) + 2) * (((X : ℝ) + 2)^4)⁻¹ :=
      add_le_add (mul_le_mul hpe (refined_log_le X hd hdX) (hd0.trans hdl) (by positivity))
        (mul_le_mul (hpl.trans (refined_log_le X hp hpX)) hde
          (sub_nonneg.mpr hdl) (by positivity))
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- Rational version of the signed small-divisor term. Both logarithms
are replaced at the same cutoff X, including for the divisor 1. -/
def refinedSmallMain (X : ℕ) : ℚ :=
  -(∑ p ∈ starts X, refinedWeight X p * ∑ d ∈ smallDivisors X p,
    ((ArithmeticFunction.moebius d : ℤ) : ℚ) * refinedWeight X d)

private theorem refined_indices {X p d : ℕ} (hp : p ∈ starts X)
    (hd : d ∈ smallDivisors X p) : d ∈ Finset.Icc 1 (X+2) := by
  have hpX := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  have hm := (Finset.mem_filter.mp hd).1
  exact Finset.mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors hm, (Nat.divisor_le hm).trans (Nat.add_le_add_right hpX 2)⟩

private theorem refined_pair_bound {X p d : ℕ} (hp : p ∈ starts X)
    (hd : d ∈ smallDivisors X p) :
    |(refinedWeight X p : ℝ) * (mob d * (refinedWeight X d : ℝ)) -
      Real.log p * (mob d * Real.log d)| ≤
        2 * ((X : ℝ) + 2) / ((X : ℝ) + 2)^4 := by
  obtain ⟨hp3,hpX⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
  obtain ⟨hd1,hdX⟩ := Finset.mem_Icc.mp (refined_indices hp hd)
  have he := refinedWeight_prod_error X (p := p) (by omega) hd1 (by omega) hdX
  rw [mul_left_comm (↑(refinedWeight X p) : ℝ) (mob d),
    mul_left_comm (Real.log p) (mob d), ← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (divisor_abs_mob d)).trans he

/-- At most (X+2)² pairs contribute, each with absolute error at most
2/(X+2)³. The constant bound holds even at the initial cutoffs. -/
theorem refinedSmallMain_error (X : ℕ) :
    |(↑(refinedSmallMain X) : ℝ) - smallMain X| ≤ 2 := by
  let t : ℝ := (X : ℝ) + 2
  let E : ℝ := 2 * t / t^4
  have ht : 1 ≤ t := by unfold t; linarith only [Nat.cast_nonneg (α := ℝ) X]
  have ht0 := zero_lt_one.trans_le ht
  have he : 0 ≤ E := by unfold E; positivity
  have hc (s : Finset ℕ) (hs : s ⊆ Finset.Icc 1 (X+2)) : (s.card : ℝ) ≤ t := by
    have hu := Finset.card_le_card hs
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hu
    unfold t
    exact_mod_cast hu
  have hstart : ((starts X).card : ℝ) ≤ t := by
    refine hc _ ?_
    intro p hp
    obtain ⟨h3,hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  simp only [refinedSmallMain, Rat.cast_neg, Rat.cast_sum, Rat.cast_mul,
    Rat.cast_intCast, smallMain, mob]
  rw [neg_sub_neg, abs_sub_comm, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ starts X, t * E := by
      refine Finset.sum_le_sum fun p hp => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _d ∈ smallDivisors X p, E :=
          Finset.sum_le_sum fun d hd => refined_pair_bound hp hd
        _ ≤ t * E := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hc _ (fun _ hd => refined_indices hp hd)) he
    _ ≤ t * (t * E) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hstart (mul_nonneg ht0.le he)
    _ ≤ 2 := by
      unfold E
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (pow_pos ht0 4)]
      calc
        _ = 2 * t^3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide : 3 ≤ (4:ℕ)))
          (by norm_num)

/-- A fixed rational saving at unbounded cutoffs with the refined small sum. -/
def ExactHarmonicGap : Prop :=
  ∃ m : ℕ, ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    rationalR X + (X : ℚ) / ((m : ℚ) + 1) ≤ refinedSmallMain X

private theorem refined_gap_cast (m X : ℕ) :
    rationalR X + (X : ℚ) / ((m : ℚ) + 1) ≤ refinedSmallMain X ↔
      R X + 1 / ((m : ℝ) + 1) * (X : ℝ) ≤ (refinedSmallMain X : ℝ) := by
  rw [← Rat.cast_le (K := ℝ)]
  simp only [Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_one, cast_rationalR]
  rw [mul_comm (1 / ((m : ℝ) + 1)) (X : ℝ), ← mul_div_assoc, mul_one]

/-- A bounded additive perturbation consumes at most half of any fixed
linear margin once X is large. The cutoff is enlarged before choosing X. -/
private theorem refined_absorb_two {δ : ℝ} (hd : 0 < δ) :
    ∃ M : ℕ, ∀ X : ℕ, M ≤ X → 2 ≤ δ/2 * (X : ℝ) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2 / (δ/2))
  refine ⟨M,?_⟩
  intro X hMX
  rw [mul_comm]
  exact (div_le_iff₀ (half_pos hd)).mp (hM.le.trans (Nat.cast_le.mpr hMX))

theorem exactHarmonicGap_iff : ExactHarmonicGap ↔ CofinalSmallExcess := by
  constructor
  · rintro ⟨m,hcut⟩
    let δ : ℝ := 1 / ((m : ℝ) + 1)
    have hd : 0 < δ := by unfold δ; positivity
    obtain ⟨M,hM⟩ := refined_absorb_two hd
    refine ⟨δ/2,half_pos hd,?_⟩
    intro N
    obtain ⟨X,hX,hq⟩ := hcut (max N M)
    obtain ⟨hN,hMX⟩ := max_le_iff.mp hX
    have hr : R X + δ * (X : ℝ) ≤ (refinedSmallMain X : ℝ) :=
      (refined_gap_cast m X).mp hq
    refine ⟨X,hN,?_⟩
    linarith only [hr,hM X hMX,(abs_le.mp (refinedSmallMain_error X)).2]
  · rintro ⟨δ,hd,hcut⟩
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt (half_pos hd)
    obtain ⟨M,hM⟩ := refined_absorb_two hd
    refine ⟨m,?_⟩
    intro N
    obtain ⟨X,hX,hr⟩ := hcut (max N M)
    obtain ⟨hN,hMX⟩ := max_le_iff.mp hX
    refine ⟨X,hN,(refined_gap_cast m X).mpr ?_⟩
    have hs := mul_le_mul_of_nonneg_right hm.le (Nat.cast_nonneg (α := ℝ) X)
    linarith only [hs,hr,hM X hMX,(abs_le.mp (refinedSmallMain_error X)).1]

/-- Comparing two rational sums needs no asymptotic estimate for the
small divisors. These cutoffs support a fixed linear amount of twin mass. -/
theorem exactHarmonicGap_iff_weighted : ExactHarmonicGap ↔ CofinalWeightedTwins :=
  exactHarmonicGap_iff.trans smallExcess_iff_weightedTwins

theorem tpc_of_exactHarmonicGap (h : ExactHarmonicGap) :
    AttackOnTPC.TwinPrimeConjecture :=
  tpc_of_twinMass_cofinal (exactHarmonicGap_iff_weighted.mp h)

/-- The comparison to the constant threshold is where the analytic
estimate for the small sum is needed. -/
theorem rhRemainderGap_iff_harmonic (ha : SmallMainApprox) :
    RHRemainderGap ↔ (_root_.RiemannHypothesis → ExactHarmonicGap) := by
  have he := (remainderGap_iff_smallExcess ha).trans exactHarmonicGap_iff.symm
  exact ⟨fun h hrh => he.mp (h hrh), fun h hrh => he.mpr (h hrh)⟩

end AttackOnTPC.RHTPC
end
