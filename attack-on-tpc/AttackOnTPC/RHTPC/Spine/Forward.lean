import AttackOnTPC.RHTPC.Spine.AnalyticInputs
import AttackOnTPC.RHTPC.Spine.Crossing
import AttackOnTPC.RHTPC.Spine.MobiusSplit
import AttackOnTPC.RHTPC.Spine.Powers
import AttackOnTPC.RHTPC.Spine.Sieve
import AttackOnTPC.RHTPC.Spine.WeightLimit

/-!
# From a positive logarithmic margin to infinitely many twins

Four errors consume at most ε X each. The main coefficient supplies at
least (1 + 5ε) X, leaving ε X in the mass supported on twin starts.
-/

set_option autoImplicit false

open Filter

namespace AttackOnTPC.RHTPC

theorem bounded_of_margin (hm : RHMargin) (hrh : _root_.RiemannHypothesis) :
    ∃ K : ℝ, ∀ X : ℕ, B X ≤ K := by
  have hp : 0 < sampleConstant := by
    exact add_pos_of_pos_of_nonneg zero_lt_one (inv_nonneg.mpr (h_nonneg 2))
  have hu : ∀ᶠ n : ℕ in atTop, 0 ≤ U n := by
    filter_upwards [hm hrh sampleConstant hp, eventually_ge_atTop (2 : ℕ)] with n hn hn2
    have he := (le_abs_self _).trans (sample_approx n hn2)
    linarith only [hn, he]
  apply B_bounded_of_rank
  filter_upwards [a_tendsto.eventually hu, floor_C_a] with k hk he
  have ht := U_le_D (a k)
  rw [he] at ht
  exact hk.trans ht

theorem mass_partition (X : ℕ) : mass X = twinMass X + powers X := by
  exact (Finset.sum_filter_add_sum_filter_not (starts X) (fun p => Nat.Prime (p+2))
    (fun p => Real.log p * ArithmeticFunction.vonMangoldt (p+2))).symm

theorem mainCoeff_gap (h : MobiusMain) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℕ in atTop, 1 + 5 * ε ≤ mainCoeff X := by
  obtain ⟨L, hL, hlim⟩ := h
  let ε := (L - 1) / 6
  have he : 0 < ε := by unfold ε; linarith only [hL]
  have hg : 1 + 5 * ε < L := by unfold ε; linarith only [hL]
  refine ⟨ε, he, ?_⟩
  filter_upwards [(tendsto_order.1 hlim).1 _ hg] with X hx
  exact le_of_lt hx

theorem twinMass_lower (hc : MobiusMain) (hm : MeanAP)
    (cx : CX_RH_TPC_MIXED_SIEVE) (hb : ∃ K : ℝ, ∀ X : ℕ, B X ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℕ in atTop, ε * (X : ℝ) ≤ twinMass X := by
  obtain ⟨ε, he, hcoeff⟩ := mainCoeff_gap hc
  refine ⟨ε, he, ?_⟩
  filter_upwards [hcoeff, bv_small hm ε he, cx_remainder_upper cx hb he,
    weight_small ε he, powers_small ε he] with X hmain hv hr hw hp
  have hcx := mul_le_mul_of_nonneg_right hmain (show (0 : ℝ) ≤ X by positivity)
  have hlog := (le_abs_self _).trans hw
  linarith only [mass_partition X, mass_split X, hcx, hv, hr, hlog, hp, smallMain_lower X]

theorem tpc_of_twinMass_lower
    (h : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℕ in atTop, ε * (X : ℝ) ≤ twinMass X) :
    AttackOnTPC.TwinPrimeConjecture := by
  obtain ⟨ε, he, hmass⟩ := h
  obtain ⟨M, hM⟩ := eventually_atTop.1 hmass
  intro N
  obtain ⟨K, hK⟩ := exists_nat_gt (twinMass N / ε)
  let X := max N (max K M)
  have hN : N ≤ X := le_max_left _ _
  have hk : K ≤ X := le_trans (le_max_left K M) (le_max_right _ _)
  have hm : M ≤ X := le_trans (le_max_right K M) (le_max_right _ _)
  have hgt : twinMass N < (X : ℝ) * ε :=
    (div_lt_iff₀ he).mp (hK.trans_le (Nat.cast_le.mpr hk))
  by_contra hn
  have heq : (starts X).filter (fun p => Nat.Prime (p+2)) =
      (starts N).filter (fun p => Nat.Prime (p+2)) := by
    ext p
    simp only [starts, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hp3, _⟩, hp⟩, hp'⟩
      have hpn : p ≤ N := le_of_not_gt (fun hlt => hn ⟨p, hlt.le, hp, hp'⟩)
      exact ⟨⟨⟨hp3, hpn⟩, hp⟩, hp'⟩
    · rintro ⟨⟨⟨hp3, hpn⟩, hp⟩, hp'⟩
      exact ⟨⟨⟨hp3, hpn.trans hN⟩, hp⟩, hp'⟩
  have hs : twinMass X = twinMass N := by
    unfold twinMass
    rw [heq]
  have ht := hM X hm
  rw [hs, mul_comm ε] at ht
  exact hgt.not_ge ht

theorem tpc_of_rh (hm : RHMargin) (hc : MobiusMain) (ha : MeanAP)
    (cx : CX_RH_TPC_MIXED_SIEVE) (hrh : _root_.RiemannHypothesis) :
    AttackOnTPC.TwinPrimeConjecture :=
  tpc_of_twinMass_lower (twinMass_lower hc ha cx (bounded_of_margin hm hrh))

end AttackOnTPC.RHTPC
