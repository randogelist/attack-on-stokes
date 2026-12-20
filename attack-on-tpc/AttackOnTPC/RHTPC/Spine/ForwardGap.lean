import AttackOnTPC.RHTPC.Spine.Forward

/-!
# Cofinal small-divisor surplus

A fixed positive relative margin at arbitrarily large cutoffs suffices.
Only the signed sum of the row errors matters at those cutoffs. The
coefficient need not converge, and no separate estimate on the sum of
absolute row errors is assumed by the forward implication.
-/

set_option autoImplicit false
noncomputable section

open Filter

namespace AttackOnTPC.RHTPC

def SmallMainGap : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    (1 + δ) * (X : ℝ) ≤ smallMain X

def signedRowError (X : ℕ) : ℝ :=
  ∑ d ∈ smallModuli X, mob d * Real.log d *
    (row X d - (X : ℝ) / (Nat.totient d : ℝ))

theorem smallMain_eq_sub_signed (X : ℕ) :
    smallMain X = mainCoeff X * (X : ℝ) - signedRowError X := by
  have hs := smallMain_sub_mainCoeff X
  simp only [neg_mul, Finset.sum_neg_distrib] at hs
  unfold signedRowError
  linarith only [hs]

/-- The gap permits cancellation across moduli and only bounds the error from above. -/
theorem smallMainGap_iff_signed :
    SmallMainGap ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
      signedRowError X ≤ (mainCoeff X - 1 - δ) * (X : ℝ) := by
  have step (δ : ℝ) (X : ℕ) :
      (1 + δ) * (X : ℝ) ≤ smallMain X ↔
        signedRowError X ≤ (mainCoeff X - 1 - δ) * (X : ℝ) := by
    rw [smallMain_eq_sub_signed]
    constructor <;> intro h <;> linarith only [h]
  unfold SmallMainGap
  simp_rw [step]

/-- Recover the cofinal condition from the two separate analytic estimates. -/
theorem smallMainGap_of_inputs (hc : MobiusMain) (ha : MeanAP) : SmallMainGap := by
  obtain ⟨ε, he, hcoeff⟩ := mainCoeff_gap hc
  refine ⟨4 * ε, by positivity, ?_⟩
  have hlarge : ∀ᶠ X : ℕ in atTop, (1 + 4 * ε) * (X : ℝ) ≤ smallMain X := by
    filter_upwards [hcoeff, bv_small ha ε he] with X hm hv
    have hl := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg X : (0 : ℝ) ≤ X)
    linarith only [hl, hv, smallMain_lower X]
  obtain ⟨M, hM⟩ := eventually_atTop.1 hlarge
  intro N
  exact ⟨max N M, le_max_left _ _, hM _ (le_max_right _ _)⟩

/-- At each sufficiently large successful cutoff the three losses consume
at most three quarters of its margin. -/
theorem twinMass_cofinal_of_gap (hg : SmallMainGap) (cx : CX_RH_TPC_MIXED_SIEVE)
    (hb : ∃ K : ℝ, ∀ X : ℕ, B X ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧ ε * (X : ℝ) ≤ twinMass X := by
  obtain ⟨δ, hδ, hgap⟩ := hg
  have he : 0 < δ / 4 := by positivity
  have ht : ∀ᶠ X : ℕ in atTop, (1 + δ) * (X : ℝ) ≤ smallMain X →
      δ / 4 * (X : ℝ) ≤ twinMass X := by
    filter_upwards [cx_remainder_upper cx hb he, weight_small (δ/4) he,
      powers_small (δ/4) he] with X hr hw hp
    intro hmain
    have hlog := (le_abs_self _).trans hw
    linarith only [mass_partition X, mass_split X, hmain, hr, hlog, hp]
  obtain ⟨M, hM⟩ := eventually_atTop.1 ht
  refine ⟨δ / 4, he, ?_⟩
  intro N
  obtain ⟨X, hX, hs⟩ := hgap (max N M)
  exact ⟨X, (le_max_left N M).trans hX, hM X ((le_max_right N M).trans hX) hs⟩

/-- A cofinal lower bound contradicts stabilization beyond any putative last twin. -/
theorem tpc_of_twinMass_cofinal
    (h : ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧ ε * (X : ℝ) ≤ twinMass X) :
    AttackOnTPC.TwinPrimeConjecture := by
  obtain ⟨ε, he, hmass⟩ := h
  intro N
  obtain ⟨K, hK⟩ := exists_nat_gt (twinMass N / ε)
  obtain ⟨X, hX, ht⟩ := hmass (max N K)
  obtain ⟨hN, hk⟩ := max_le_iff.mp hX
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
  rw [hs, mul_comm ε] at ht
  exact hgt.not_ge ht

theorem tpc_of_gap (hm : RHMargin) (hg : SmallMainGap)
    (cx : CX_RH_TPC_MIXED_SIEVE) (hrh : _root_.RiemannHypothesis) :
    AttackOnTPC.TwinPrimeConjecture :=
  tpc_of_twinMass_cofinal (twinMass_cofinal_of_gap hg cx (bounded_of_margin hm hrh))

end AttackOnTPC.RHTPC
