import AttackOnTPC.RHTPC.Spine.MellinRates

/-!
# Cofinal estimates for the original rank energy

Only one joint sequence of cutoffs is needed. A second route permits
arbitrary cutoffs, with exponent as close to four as desired.
-/

set_option autoImplicit false
open Filter

namespace AttackOnTPC.RHTPC

def MixedAt (X : ℕ) : Prop :=
  S X + (X:ℝ)^3 * R X ≤ (X:ℝ)^4 + B X / 2

def CofinalMixedTwins : Prop :=
  ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧ TwinAt X ∧ MixedAt X

def CofinalFourthBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧ B X ≤ (X:ℝ)^((4:ℝ)+ε)

theorem cofinalMixedTwins_of_tpc (cx : CX_RH_TPC_MIXED_SIEVE)
    (ht : AttackOnTPC.TwinPrimeConjecture) : CofinalMixedTwins := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 cx
  intro N
  obtain ⟨X,hX,hpair⟩ := ht (max N K)
  exact ⟨X,(le_max_left _ _).trans hX,hpair,hK X ((le_max_right _ _).trans hX)⟩

theorem pointwise_sieve_cap {X : ℕ} (h3 : 3 ≤ X) (hB : B X ≤ S X) (hc : MixedAt X) :
    (deficit X)^2 ≤ deficitCap X := by
  have hx2 : (2:ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
  have hn := pow_nonneg (divisor_H_nonneg ((X+2)^2)) 3
  have hr : |R X| ≤ (2 * (X:ℝ)) * H ((X+2)^2)^3 :=
    (abs_R_le X).trans (mul_le_mul_of_nonneg_right (by linarith only [hx2]) hn)
  have hb : B X ≤ 2 * ((X:ℝ)^4 + (X:ℝ)^3 * |R X|) := by
    have hl := mul_le_mul_of_nonneg_left (neg_le_abs (R X))
      (show (0:ℝ) ≤ (X:ℝ)^3 by positivity)
    unfold MixedAt at hc
    linarith only [hc,hl,hB]
  have hr4 := mul_le_mul_of_nonneg_left hr (show (0:ℝ) ≤ (X:ℝ)^4 by positivity)
  have hb' := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) X)
  unfold deficitCap
  linarith only [deficit_sq_le X, hb', hr4]

theorem pointwise_twin_cap {X : ℕ} (h3 : 3 ≤ X) (ht : TwinAt X) (hc : MixedAt X) :
    (deficit X)^2 ≤ deficitCap X :=
  pointwise_sieve_cap h3 (B_le_S_at_twin h3 ht) hc

/-- At these cutoffs the last survivor can be a prime whose translate is
composite. The proof only needs its contribution to the sieve sum. -/
def CofinalMixedSurvivors : Prop :=
  ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧ X ∈ survivors X ∧ MixedAt X

theorem rh_of_cofinal_survivors (h : DeficitTest) (hs : CofinalMixedSurvivors) :
    _root_.RiemannHypothesis := by
  by_contra hf
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h hf)
  obtain ⟨X,hX,ht,hc⟩ := hs (max 3 N)
  exact (hN X ((le_max_right _ _).trans hX)).not_ge
    (pointwise_sieve_cap ((le_max_left _ _).trans hX)
      (Finset.single_le_sum (f := B) (fun p _ => B_nonneg p) ht) hc)

theorem rh_of_cofinal_mixed (h : DeficitTest) (hs : CofinalMixedTwins) :
    _root_.RiemannHypothesis := by
  apply rh_of_cofinal_survivors h
  intro N
  obtain ⟨X,hX,ht,hc⟩ := hs (max 3 N)
  exact ⟨X,(le_max_right _ _).trans hX,
    twin_mem_survivors ((le_max_left _ _).trans hX) ht,hc⟩

theorem eventual_B_growth (h : MellinRates) (hf : ¬ _root_.RiemannHypothesis) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℕ in atTop, (X:ℝ)^((4:ℝ)+ε) < B X := by
  have hr := deficitRatio_of_packetGap (packetGap_of_coefficients (coefficients_of_rates h))
  obtain ⟨δ,hδ,hw⟩ := power_of_deficitRatio hr hf
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hw, eventually_ge_atTop (2:ℕ)] with X hX h2
  have hx : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hp := zero_lt_one.trans hx
  have hs := (pow_le_pow_left₀ (Real.rpow_nonneg hp.le _) hX 2).trans (deficit_sq_le X)
  apply lt_of_mul_lt_mul_left _ hp.le
  refine lt_of_lt_of_le ?_ hs
  rw [← Real.rpow_mul_natCast hp.le,
    show (X:ℝ) * (X:ℝ)^((4:ℝ)+δ) = (X:ℝ)^(1+((4:ℝ)+δ)) by
      rw [Real.rpow_add hp 1 ((4:ℝ)+δ), Real.rpow_one]]
  apply Real.rpow_lt_rpow_of_exponent_lt hx
  push_cast
  linarith only [hδ]

theorem rh_of_cofinal_fourth (h : MellinRates) (hs : CofinalFourthBound) :
    _root_.RiemannHypothesis := by
  by_contra hf
  obtain ⟨ε,hε,hg⟩ := eventual_B_growth h hf
  obtain ⟨N,hN⟩ := eventually_atTop.1 hg
  obtain ⟨X,hX,hb⟩ := hs ε hε N
  exact (hN X hX).not_ge hb

end AttackOnTPC.RHTPC
