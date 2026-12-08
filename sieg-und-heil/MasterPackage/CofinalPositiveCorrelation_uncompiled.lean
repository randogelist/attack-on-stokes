import MasterPackage.AffinePrimePowerNativeBoundV32

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.CofinalPositiveCorrelation

open ChallengerDefinitions ArithmeticSpecialisations
open AffineTailTwinReductionV30 AffinePrimePowerStrippingV31
open AffinePrimePowerNativeBoundV32

/-!
SOURCE ONLY — UNCOMPILED.
A cofinal positive LOWER bound, rather than a full or subsequential
correlation limit, suffices for genuine affine prime patterns.
No singular-series convergence or positivity is needed for this implication:
the positive lower bound is the explicit arithmetic premise.
-/

def CofinalPositiveCorrelation (S : FiniteAffineSystem) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, ∃ X : ℕ, R ≤ X ∧
    c ≤ S.weightedCorrelation X / (X : ℝ)

def AllAffineCofinalPositive : Prop :=
  ∀ S : FiniteAffineSystem, S.Eligible → CofinalPositiveCorrelation S

/-- If there are no prime patterns after R, the prime-only weighted prefix
stabilizes. This does not assert any correlation estimate. -/
theorem primePatternMass_constant_of_no_tail
    (S : FiniteAffineSystem) (R X : ℕ) (hRX : R ≤ X)
    (hNo : ∀ n : ℕ, R ≤ n → ¬ S.PrimePatternAt n) :
    affinePrimePatternMass S 1 X = affinePrimePatternMass S 1 R := by
  classical
  unfold affinePrimePatternMass
  symm
  apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hRX)
  intro n hn hnot
  have hRn : R ≤ n := by
    simp only [Finset.mem_Icc] at hn hnot
    omega
  simp [hNo n hRn]

/-- A positive cofinal correlation lower bound forces literal prime tails. -/
theorem COFINAL_POSITIVE_CORRELATION_TO_PATTERN
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (h : CofinalPositiveCorrelation S) :
    ∀ R : ℕ, ∃ n : ℕ, R ≤ n ∧ S.PrimePatternAt n := by
  classical
  obtain ⟨c, hc, hco⟩ := h
  intro R
  by_contra hn
  push_neg at hn
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp
    (NATIVE_AFFINE_CONTAMINATION_VANISHES S hSlopes))
    (c / 2) (by linarith)
  obtain ⟨M, hM⟩ := exists_nat_gt
    (2 * affinePrimePatternMass S 1 R / c)
  obtain ⟨X, hX, hLower⟩ := hco (max R (max K (M + 1)))
  have hRX : R ≤ X := (le_max_left _ _).trans hX
  have hKX : K ≤ X := (le_max_left _ _).trans
    ((le_max_right R (max K (M + 1))).trans hX)
  have hMX : M + 1 ≤ X := (le_max_right _ _).trans
    ((le_max_right R (max K (M + 1))).trans hX)
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hConst := primePatternMass_constant_of_no_tail S R X hRX hn
  have hCont : affinePrimePowerContamination S 1 X / (X : ℝ) < c / 2 := by
    have hdist := hK X hKX
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  have hMassBound : affinePrimePatternMass S 1 X / (X : ℝ) < c / 2 := by
    rw [hConst]
    apply (div_lt_iff₀ hx).mpr
    have hM' : 2 * affinePrimePatternMass S 1 R / c < (X : ℝ) :=
      hM.trans_le (by exact_mod_cast (show M ≤ X by omega))
    have hm := (div_lt_iff₀ hc).mp hM'
    nlinarith only [hm]
  have hsplit : S.weightedCorrelation X / (X : ℝ) =
      affinePrimePatternMass S 1 X / (X : ℝ) +
      affinePrimePowerContamination S 1 X / (X : ℝ) := by
    change affineTailWeightedMass S 1 X / (X : ℝ) = _
    rw [affineTailWeightedMass_decomposition, add_div]
  linarith

theorem COFINAL_POSITIVE_CORRELATION_TO_DICKSON
    (h : AllAffineCofinalPositive) : FiniteAffineSystem.DicksonConjecture := by
  intro S hEligible
  exact COFINAL_POSITIVE_CORRELATION_TO_PATTERN S hEligible.2.1 (h S hEligible)

theorem COFINAL_POSITIVE_CORRELATION_TO_TPC
    (h : CofinalPositiveCorrelation (pairPattern 2).toAffineSystem) :
    AttackOnTPC.TwinPrimeConjecture := by
  intro R
  obtain ⟨n, hn, hp⟩ := COFINAL_POSITIVE_CORRELATION_TO_PATTERN
    (pairPattern 2).toAffineSystem twinPair_eligible.2.1 h R
  exact ⟨n, hn, twinAt_of_pairPattern_primePattern hp⟩

/-- A positive subsequential limit supplies the weaker cofinal lower bound. -/
theorem cofinalPositive_of_positive_limit_along
    (S : FiniteAffineSystem) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    {σ : ℝ} (hσ : 0 < σ)
    (h : Tendsto (fun j : ℕ =>
      S.weightedCorrelation (φ j) / (φ j : ℝ)) atTop (𝓝 σ)) :
    CofinalPositiveCorrelation S := by
  refine ⟨σ / 2, by linarith, ?_⟩
  intro R
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp h) (σ / 2) (by linarith)
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_atTop.1 hφ) R)
  let j := max J K
  refine ⟨φ j, hK j (le_max_right _ _), ?_⟩
  have hh := hJ j (le_max_left _ _)
  rw [Real.dist_eq] at hh
  linarith [(abs_lt.mp hh).1]

#print axioms COFINAL_POSITIVE_CORRELATION_TO_PATTERN
#print axioms COFINAL_POSITIVE_CORRELATION_TO_DICKSON
#print axioms COFINAL_POSITIVE_CORRELATION_TO_TPC
#print axioms cofinalPositive_of_positive_limit_along

end MasterPackage.CofinalPositiveCorrelation
