import ForwardTPC.RemainderGap.Spine.Coefficient
import ForwardTPC.RemainderGap.Spine.Comparison
import ForwardTPC.RemainderGap.Spine.Progressions

/-!
# A forward implication using only cubes with large coefficients
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

/-- Only cubes carrying a large coefficient need the upper bound.
Both signed contributions are tested together. -/
def JointCubeCap (a b : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, a < mainCoeff (k^3) →
    R (k^3) + signedRowError (k^3) ≤ b * ((k^3 : ℕ) : ℝ)

/-- The coefficient crosses a arbitrarily late. The cap therefore yields
a positive surplus at the very same cubes. No coefficient limit is needed. -/
theorem twinMass_of_jointCubeCap {a b c : ℝ} (ha : 0 ≤ a) (hlt : a < twinSeries)
    (hc : c < a - b) (hcap : JointCubeCap a b) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ N ≤ k^3 ∧ c * ((k^3 : ℕ) : ℝ) ≤ twinMass (k^3) := by
  let ε := (a-b-c)/2
  have he : 0 < ε := half_pos (sub_pos.mpr hc)
  obtain ⟨M,hM⟩ := eventually_atTop.1 hcap
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((weight_small ε he).and (powers_small ε he))
  obtain ⟨k,hk,hcoeff⟩ := cofinal_coeff_above ha hlt (max (max N M) (max L 1))
  have hk1 : 1 ≤ k := by omega
  have hk3 : k ≤ k^3 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hk1 (by decide : 1 ≤ (3:ℕ)))
  obtain ⟨hw,hp⟩ := hL (k^3) (by omega)
  have hu := hM k (by omega) hcoeff
  have hl := mul_le_mul_of_nonneg_right hcoeff.le (Nat.cast_nonneg (α := ℝ) (k^3))
  refine ⟨k,by omega,by omega,?_⟩
  have hw' := (abs_le.mp hw).2
  unfold ε at hw' hp
  linarith only [hu,hl,hw',hp,smallMain_eq_sub_signed (k^3),
    mass_partition (k^3),mass_split (k^3)]

theorem tpc_of_jointCubeCap {a b : ℝ} (ha : 0 ≤ a) (hlt : a < twinSeries)
    (hba : b < a) (hcap : JointCubeCap a b) : AttackOnTPC.TwinPrimeConjecture := by
  obtain ⟨c,hc,hc'⟩ := exists_between (sub_pos.mpr hba)
  refine tpc_of_twinMass_cofinal ⟨c,hc,?_⟩
  intro N
  obtain ⟨k,_,hn,hx⟩ := twinMass_of_jointCubeCap ha hlt hc' hcap N
  exact ⟨k^3,hn,hx⟩

/-- The comparison bounds R at all large cutoffs. The signed error
costs arbitrarily little on the same cutoffs. -/
theorem jointCubeCap_of_mixed (cx : CX_RH_TPC_MIXED_SIEVE) (h : SubquarticEnergy)
    (hr : SignedRowUpper) (a : ℝ) {b : ℝ} (hb : 1 < b) : JointCubeCap a b := by
  have he := half_pos (sub_pos.mpr hb)
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((remainder_of_subquartic cx h he).and (hr _ he))
  unfold JointCubeCap
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (1:ℕ)] with k hm hk
  intro _
  have hk3 : k ≤ k^3 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hk (by decide : 1 ≤ (3:ℕ)))
  obtain ⟨hu,hs⟩ := hM (k^3) (hm.trans hk3)
  linarith only [hu,hs]

/-- Every slope strictly below the predicted saving is attained along
unbounded cubes. No assertion about a lower limit is used here. -/
theorem twinMass_cubes_of_mixed (cx : CX_RH_TPC_MIXED_SIEVE) (h : SubquarticEnergy)
    (hr : SignedRowUpper) {c : ℝ} (hc : 0 < c) (hcs : c < twinSeries - 1) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ N ≤ k^3 ∧ c * ((k^3 : ℕ) : ℝ) ≤ twinMass (k^3) := by
  obtain ⟨a,hca,ha⟩ := exists_between (show c + 1 < twinSeries by linarith only [hcs])
  obtain ⟨b,hb,hbc⟩ := exists_between (show 1 < a - c by linarith only [hca])
  exact twinMass_of_jointCubeCap (by linarith only [hca,hc]) ha (by linarith only [hbc])
    (jointCubeCap_of_mixed cx h hr a hb) N

/-- Count by the smaller prime, just as in twinMass. -/
def twinStartCount (X : ℕ) : ℕ :=
  ((starts X).filter (fun p => Nat.Prime (p+2))).card

theorem twinMass_le_startCount (X : ℕ) :
    twinMass X ≤ (twinStartCount X : ℝ) * (Real.log ((X:ℝ)+2))^2 := by
  unfold twinMass twinStartCount
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨hstart,ht⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp3,hpX⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hstart).1
  have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hl : (p:ℝ) ≤ X := Nat.cast_le.mpr hpX
  have h2 : (1:ℝ) ≤ (p:ℝ)+2 := by linarith only [hp0]
  have hu : (p:ℝ)+2 ≤ (X:ℝ)+2 := by linarith only [hl]
  rw [ArithmeticFunction.vonMangoldt_apply_prime ht, Nat.cast_add, Nat.cast_two, sq]
  exact mul_le_mul (Real.log_le_log hp0 (by linarith only [hu]))
    (Real.log_le_log (by positivity) hu) (Real.log_nonneg h2)
    (Real.log_nonneg (h2.trans hu))

/-- The gap gives a positive normalized count along a subsequence.
The comparison with log(X+2) covers the upper member of the pair. -/
theorem cofinal_count_of_weighted (h : CofinalWeightedTwins) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
      c * (X:ℝ) ≤ (twinStartCount X : ℝ) * (Real.log ((X:ℝ)+2))^2 := by
  obtain ⟨c,hc,hcut⟩ := h
  refine ⟨c,hc,?_⟩
  intro N
  obtain ⟨X,hX,hw⟩ := hcut N
  exact ⟨X,hX,hw.trans (twinMass_le_startCount X)⟩

theorem count_cubes_of_mixed (cx : CX_RH_TPC_MIXED_SIEVE) (h : SubquarticEnergy)
    (hr : SignedRowUpper) {c : ℝ} (hc : 0 < c) (hcs : c < twinSeries - 1) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ N ≤ k^3 ∧ c * ((k^3 : ℕ) : ℝ) ≤
      (twinStartCount (k^3) : ℝ) * (Real.log (((k^3 : ℕ) : ℝ)+2))^2 := by
  obtain ⟨k,hn,hn',hw⟩ := twinMass_cubes_of_mixed cx h hr hc hcs N
  exact ⟨k,hn,hn',hw.trans (twinMass_le_startCount (k^3))⟩

end AttackOnTPC.RHTPC
end
