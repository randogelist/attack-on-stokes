import ForwardTPC.RemainderGap.Spine.Harmonic
import ForwardTPC.RemainderGap.Spine.Joint

/-!
# Counting twin starts and preserving any strict saving
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

/-- The starts at most √(X+2) cost at most one squared logarithm each.
For every later start both logarithmic weights are at least half the final one. -/
theorem twinCount_le_mass_early (X : ℕ) :
    (twinStartCount X : ℝ) * (Real.log ((X : ℝ)+2))^2 ≤
      4 * twinMass X + Real.sqrt ((X:ℝ)+2) * (Real.log ((X:ℝ)+2))^2 := by
  let T := (starts X).filter (fun p => Nat.Prime (p+2))
  let y := (X : ℝ) + 2
  let K := ⌊Real.sqrt y⌋₊
  have hy : 1 ≤ y := by unfold y; linarith only [Nat.cast_nonneg (α := ℝ) X]
  have hy0 := zero_lt_one.trans_le hy
  have hp3 {p : ℕ} (hp : p ∈ T) : 3 ≤ p :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
  have hcard : ((T.filter (fun p => p ≤ K)).card : ℝ) ≤ Real.sqrt y := by
    have hsub : T.filter (fun p => p ≤ K) ⊆ Finset.Icc 1 K := by
      intro p hp
      obtain ⟨ht,hk⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 3) (hp3 ht), hk⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.sqrt_nonneg y))
  have hterm (p : ℕ) (hp : p ∈ T) :
      (Real.log y)^2 ≤
        4 * (Real.log p * ArithmeticFunction.vonMangoldt (p+2)) +
          (if p ≤ K then (Real.log y)^2 else 0) := by
    have h3 := hp3 hp
    have h1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have hl := Real.log_nonneg h1
    by_cases h : p ≤ K
    · rw [if_pos h]
      exact le_add_of_nonneg_left (mul_nonneg (by norm_num)
        (mul_nonneg hl ArithmeticFunction.vonMangoldt_nonneg))
    rw [if_neg h, add_zero, ArithmeticFunction.vonMangoldt_apply_prime
      (Finset.mem_filter.mp hp).2]
    have hs : Real.sqrt y ≤ (p:ℝ) := le_of_not_ge (fun he => h (Nat.le_floor he))
    have hsq : y ≤ (p:ℝ)^2 :=
      (Real.sq_sqrt hy0.le).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg y) hs 2)
    have hlog := Real.log_le_log hy0 hsq
    rw [Real.log_pow, Nat.cast_two] at hlog
    have hlog' : Real.log y ≤ 2 * Real.log (p+2 : ℕ) :=
      hlog.trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log (zero_lt_one.trans_le h1) (Nat.cast_le.mpr (by omega))) (by norm_num))
    calc
      _ = Real.log y * Real.log y := sq _
      _ ≤ (2 * Real.log p) * (2 * Real.log (p+2 : ℕ)) :=
        mul_le_mul hlog hlog' (Real.log_nonneg hy) (mul_nonneg (by norm_num) hl)
      _ = _ := by ring
  calc
    _ = ∑ _p ∈ T, (Real.log y)^2 := by
      change (T.card : ℝ) * (Real.log y)^2 = _
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ T, (4 * (Real.log p * ArithmeticFunction.vonMangoldt (p+2)) +
          (if p ≤ K then (Real.log y)^2 else 0)) := Finset.sum_le_sum hterm
    _ = 4 * twinMass X + ((T.filter (fun p => p ≤ K)).card : ℝ) * (Real.log y)^2 := by
      unfold twinMass
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard (sq_nonneg _))

private theorem twin_early_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, Real.sqrt ((X:ℝ)+2) * (Real.log ((X:ℝ)+2))^2 ≤ ε * (X:ℝ) := by
  obtain ⟨Y,hY⟩ := eventually_atTop.1
    ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1 / 2)).bound (half_pos he))
  obtain ⟨N,hN⟩ := exists_nat_gt Y
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2:ℕ)] with X hn hx
  let y : ℝ := (X:ℝ)+2
  have hy : 0 ≤ y := by unfold y; positivity
  have hxy : (X:ℝ) ≤ y := le_add_of_nonneg_right (by norm_num)
  have hb := hY y ((hN.le.trans (Nat.cast_le.mpr hn)).trans hxy)
  change ‖Real.log y ^ (2:ℝ)‖ ≤ ε / 2 * ‖y ^ (1 / 2:ℝ)‖ at hb
  rw [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hb
  refine (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)).trans ?_
  rw [mul_left_comm, Real.mul_self_sqrt hy]
  have h2 : (2:ℝ) ≤ X := by exact_mod_cast hx
  unfold y
  linarith only [mul_le_mul_of_nonneg_left h2 he.le]

/-- A positive count after multiplying by log²(X+2) at arbitrarily late X. -/
def CofinalTwinCount : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    c * (X:ℝ) ≤ (twinStartCount X : ℝ) * (Real.log ((X:ℝ)+2))^2

theorem weightedTwins_iff_count : CofinalWeightedTwins ↔ CofinalTwinCount := by
  refine ⟨cofinal_count_of_weighted,?_⟩
  rintro ⟨c,hc,hcut⟩
  obtain ⟨M,hM⟩ := eventually_atTop.1 (twin_early_small (half_pos hc))
  refine ⟨c/8,by positivity,?_⟩
  intro N
  obtain ⟨X,hX,hb⟩ := hcut (max N M)
  obtain ⟨hN,hMX⟩ := max_le_iff.mp hX
  refine ⟨X,hN,?_⟩
  linarith only [hb,hM X hMX,twinCount_le_mass_early X]

theorem exactHarmonicGap_iff_count : ExactHarmonicGap ↔ CofinalTwinCount :=
  exactHarmonicGap_iff_weighted.trans weightedTwins_iff_count

theorem remainderGap_iff_count (ha : SmallMainApprox) :
    RemainderGap ↔ CofinalTwinCount :=
  (remainderGap_iff_weightedTwins ha).trans weightedTwins_iff_count

theorem rhRemainderGap_iff_count (ha : SmallMainApprox) :
    RHRemainderGap ↔ (_root_.RiemannHypothesis → CofinalTwinCount) :=
  ⟨fun h hrh => (remainderGap_iff_count ha).mp (h hrh),
   fun h hrh => (remainderGap_iff_count ha).mpr (h hrh)⟩

theorem tpc_of_cofinalCount (hc : CofinalTwinCount) : AttackOnTPC.TwinPrimeConjecture :=
  tpc_of_twinMass_cofinal (weightedTwins_iff_count.mpr hc)

/-- A strict margin c below the constant transfers without losing
a fixed fraction. The four costs share only the extra slack. -/
theorem twinMass_of_strict_margin (ht : UpperMobiusTail) (hr : SignedRowUpper)
    {c : ℝ} (hg : Filter.liminf normalizedLargeR atTop < ((twinSeries-c : ℝ) : EReal))
    (N : ℕ) : ∃ X : ℕ, N ≤ X ∧ c * (X:ℝ) ≤ twinMass X := by
  obtain ⟨b,hl,hu⟩ := EReal.exists_between_coe_real hg
  have hb : b < twinSeries - c := EReal.coe_lt_coe_iff.mp hu
  let ε := (twinSeries-c-b)/4
  have he : 0 < ε := div_pos (sub_pos.mpr hb) (by norm_num)
  have hf : ∃ᶠ X : ℕ in atTop, normalizedLargeR X < (b : EReal) :=
    frequently_lt_of_liminf_lt (h := hl)
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((coeff_lower_of_tail ht he).and
    ((hr ε he).and ((weight_small ε he).and (powers_small ε he))))
  obtain ⟨X,hX,hlt⟩ := frequently_atTop.mp hf (max (max N M) 1)
  have hx : (0:ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hdiv : R X / (X:ℝ) < b := EReal.coe_lt_coe_iff.mp hlt
  have hR := (div_lt_iff₀ hx).mp hdiv
  obtain ⟨hc,hs,hw,hp⟩ := hM X (by omega)
  have hmain := mul_le_mul_of_nonneg_right hc hx.le
  have hw' := (abs_le.mp hw).2
  refine ⟨X,by omega,?_⟩
  unfold ε at hmain hs hw' hp
  linarith only [hR,hmain,hs,hw',hp,smallMain_eq_sub_signed X,mass_split X,mass_partition X]

theorem count_of_strict_margin (ht : UpperMobiusTail) (hr : SignedRowUpper)
    {c : ℝ} (hg : Filter.liminf normalizedLargeR atTop < ((twinSeries-c : ℝ) : EReal))
    (N : ℕ) : ∃ X : ℕ, N ≤ X ∧
      c * (X:ℝ) ≤ (twinStartCount X : ℝ) * (Real.log ((X:ℝ)+2))^2 := by
  obtain ⟨X,hN,hc⟩ := twinMass_of_strict_margin ht hr hg N
  exact ⟨X,hN,hc.trans (twinMass_le_startCount X)⟩

end AttackOnTPC.RHTPC
end
