import MasterPackage.WeilWheelSixCovarianceV37_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.WeilWheelSixSharpFrontierV37

open LiteralPairGramV35
open WeilTwoPointGramV36
open WeilTwoPointMarginAtlasV36
open WeilWheelSixCovarianceV37
open AttackOnTPC.TraceReceiver
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.SignedMinorArc

attribute [local instance] Classical.propDecidable

/-!
# Sharp local-wheel frontier

This file completes the normalized-margin equivalence at the wheel-six
cutoff and identifies the limiting boundary forced by a finite twin set.

No-twins-in-the-tail plus the classical first moments forces K_N -> -9.
This is NOT a biconditional with finiteness: infinitely many sufficiently
sparse twin pairs could also have vanishing normalized log mass.

The simple alternating nonnegative coefficient example shows why the
individual mean values and finite Gram positivity do not prove a strict
covariance margin. It is not a counterexample to the actual AHVRPNT
or prime number theorem in every arithmetic progression.

Prepared uncompiled source.
-/

theorem primeLogMass_mono {X Y : ℕ} (h : X ≤ Y) :
    pairPrimeLogMass 2 X ≤ pairPrimeLogMass 2 Y := by
  classical
  unfold pairPrimeLogMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl h)
  intro n _ _
  split_ifs
  · exact mul_nonneg (Real.log_natCast_nonneg n)
      (Real.log_natCast_nonneg (n+2))
  · exact le_rfl

theorem wheelProductMean_nonneg
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (N : ℕ) :
    0 ≤ wheelProductMean A N := by
  unfold wheelProductMean cellMean
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro m _
    exact mul_nonneg (primeOnlyReadout_nonneg A hA _) (primeOnlyReadout_nonneg A hA _)
  · positivity

/-- Monotonicity transfers the positive mass margin at arbitrary cutoffs
    to the next wheel cutoff. The constant exceptional mass is absorbed. -/
theorem primeLogMargin_to_wheelProductMargin
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (h : CofinalPositive (fun X => pairPrimeLogMass 2 X / (X : ℝ))) :
    CofinalPositive (wheelProductMean A) := by
  obtain ⟨c, hc, hg⟩ := h
  obtain ⟨K, hK⟩ := exists_nat_gt (2*exceptionalTwinMass/c)
  refine ⟨c/2, by positivity, ?_⟩
  intro R
  obtain ⟨X, hX, hXp, hCorr⟩ := hg (max K (6*(R+1)))
  let N := X/6
  let M := N+1
  have hKX : K ≤ X := (le_max_left _ _).trans hX
  have hRX : 6*(R+1) ≤ X := (le_max_right _ _).trans hX
  have hNR : R ≤ N := by dsimp [N]; omega
  have hNp : 0 < N := by dsimp [N]; omega
  have h6 : X ≤ 6*M := by dsimp [M,N]; omega
  have hMX : M ≤ X := by dsimp [M,N]; omega
  have hM : 0 < (M : ℝ) := by dsimp [M]; positivity
  have hx : 0 < (X : ℝ) := by exact_mod_cast hXp
  have hMXr : (M : ℝ) ≤ X := by exact_mod_cast hMX
  have hMass := (lt_div_iff₀ hx).mp hCorr
  have hMono := primeLogMass_mono h6
  have hBig : c*(X : ℝ) <
      exceptionalTwinMass + (M : ℝ)*wheelProductMean A N := by
    calc
      _ < pairPrimeLogMass 2 X := hMass
      _ ≤ pairPrimeLogMass 2 (6*M) := hMono
      _ = _ := WHEEL_SIX_EXACT_LOG_MASS A hA N
  have hSmall : 2*exceptionalTwinMass < c*(X : ℝ) := by
    have hh := hK.trans_le (show (K : ℝ) ≤ X by exact_mod_cast hKX)
    have hh' := (div_lt_iff₀ hc).mp hh
    simpa only [mul_comm] using hh'
  have hScale := mul_le_mul_of_nonneg_left hMXr (show 0 ≤ c/2 by positivity)
  have hProd : (M : ℝ)*(c/2) < (M : ℝ)*wheelProductMean A N := by
    nlinarith only [hBig, hSmall, hScale]
  exact ⟨N, hNR, hNp, (mul_lt_mul_left hM).mp hProd⟩

theorem WHEEL_PRODUCT_MARGIN_IFF_PRIME_LOG_MARGIN
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    CofinalPositive (wheelProductMean A) ↔
      CofinalPositive (fun X => pairPrimeLogMass 2 X / (X : ℝ)) :=
  ⟨wheelProductMargin_to_primeLogMargin A hA,
    primeLogMargin_to_wheelProductMargin A hA⟩

theorem WEIL_WHEEL_COVARIANCE_IFF_SPECTRAL_MARGIN
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (hAP : LiteralModSixPrimeLogMeans) :
    WheelSixCovarianceMargin weilReadout ↔ WeilTwinPositiveMargin := by
  have hA := WEIL_EXACT_RATIO_READOUT hW hRH
  have hMeans := (WHEEL_FIRST_MOMENTS_IFF_LITERAL_AP weilReadout hA).mpr hAP
  exact (WHEEL_COVARIANCE_MARGIN_IFF_PRODUCT_MARGIN weilReadout hMeans).trans
    ((WHEEL_PRODUCT_MARGIN_IFF_PRIME_LOG_MARGIN weilReadout hA).trans
      (WEIL_TWIN_MARGIN_IFF_PRIME_LOG_MARGIN hW hRH).symm)

/-- There is a non-strict asymptotic lower floor at -9, using only
    nonnegative prime-only weights and the two first moments. -/
theorem WHEEL_COVARIANCE_ASYMPTOTIC_FLOOR
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (hMeans : WheelSixFirstMoments A) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, -9-ε ≤ wheelCenteredCovariance A N := by
  have h := WHEEL_CENTERING_ERROR_VANISHES A hMeans
  filter_upwards [(tendsto_order.1 h).2 ε hε] with N hN
  have hn := wheelProductMean_nonneg A hA N
  linarith

/-- Without any twins beyond R, the normalized wheel product tends to zero.
    The finite exceptional term is retained in the exact identity. -/
theorem WHEEL_PRODUCT_TENDS_ZERO_OF_EMPTY_TAIL
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (R : ℕ) (hEmpty : ∀ n : ℕ, R ≤ n → ¬ AttackOnTPC.TwinAt n) :
    Tendsto (wheelProductMean A) atTop (𝓝 0) := by
  let B := prefixBound A R
  have hBound (N : ℕ) :
      wheelProductMean A N ≤ B/((N+1 : ℕ) : ℝ) := by
    have h := weightedCorrelation_bounded_of_empty_tail A hA R hEmpty
      (6*(N+1)+2)
    rw [SIGNED_ARC_CORRELATION_EQ_PAIR_LOG_MASS A hA (6*(N+1)),
      WHEEL_SIX_EXACT_LOG_MASS A hA N] at h
    apply (le_div_iff₀ (show 0 < ((N+1 : ℕ) : ℝ) by positivity)).2
    dsimp [B]
    nlinarith only [h, exceptionalTwinMass_nonneg]
  have hlim : Tendsto (fun N : ℕ => B/((N+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun N : ℕ => 1/((N : ℝ)+1)) atTop (𝓝 0)).const_mul B
    simpa [Nat.cast_add, div_eq_mul_inv, mul_zero] using h
  exact squeeze_zero (wheelProductMean_nonneg A hA) hBound hlim

/-- Exact limiting covariance boundary under a finite twin set. -/
theorem WHEEL_COVARIANCE_TENDS_NEG_NINE_OF_NOT_TPC
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (hMeans : WheelSixFirstMoments A)
    (hNot : ¬ AttackOnTPC.TwinPrimeConjecture) :
    Tendsto (wheelCenteredCovariance A) atTop (𝓝 (-9 : ℝ)) := by
  classical
  have hEmpty : ∃ R : ℕ, ∀ n : ℕ, R ≤ n → ¬ AttackOnTPC.TwinAt n := by
    unfold AttackOnTPC.TwinPrimeConjecture at hNot
    push_neg at hNot
    exact hNot
  obtain ⟨R, hR⟩ := hEmpty
  have hp := WHEEL_PRODUCT_TENDS_ZERO_OF_EMPTY_TAIL A hA R hR
  have he := WHEEL_CENTERING_ERROR_VANISHES A hMeans
  have h := (hp.sub he).sub (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => (9 : ℝ)) atTop (𝓝 9))
  have heq : (fun N : ℕ => wheelProductMean A N -
      (wheelProductMean A N - (wheelCenteredCovariance A N+9))-9) =
      wheelCenteredCovariance A := by
    funext N
    ring
  simpa only [heq, sub_self, zero_sub] using h

/-- A boundary-avoiding limit is sufficient even without assuming an exact
    Hardy--Littlewood limit. This formulation is not necessary for TPC. -/
theorem WHEEL_COVARIANCE_NONBOUNDARY_TO_TPC
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (hMeans : WheelSixFirstMoments A)
    (hNonBoundary : ¬ Tendsto (wheelCenteredCovariance A)
      atTop (𝓝 (-9 : ℝ))) :
    AttackOnTPC.TwinPrimeConjecture := by
  by_contra ht
  exact hNonBoundary (WHEEL_COVARIANCE_TENDS_NEG_NINE_OF_NOT_TPC A hA hMeans ht)

/-! A non-arithmetic countermodel to a purely one-point Gram argument. -/
def alternatingLeft (m : ℕ) : ℝ :=
  if m%2=0 then 6 else 0

def alternatingRight (m : ℕ) : ℝ :=
  6-alternatingLeft m

theorem alternating_nonneg (m : ℕ) :
    0 ≤ alternatingLeft m ∧ 0 ≤ alternatingRight m := by
  unfold alternatingRight alternatingLeft
  split_ifs <;> norm_num

theorem alternating_pointwise (m : ℕ) :
    alternatingLeft m*alternatingRight m = 0 ∧
    (alternatingLeft m-3)*(alternatingRight m-3) = -9 := by
  unfold alternatingRight alternatingLeft
  split_ifs <;> norm_num

theorem alternating_left_sum_even (k : ℕ) :
    (∑ m ∈ Finset.range (2*k), alternatingLeft m) = 6*(k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = (2*k+1)+1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [alternatingLeft, show (2*k)%2=0 by omega,
      show (2*k+1)%2≠0 by omega]
    <;> ring

/-- Both individual sample means are exactly 3 at arbitrarily large common
    even-sized cutoffs, and their centered Gram is exactly -9 at ALL cutoffs. -/
theorem alternating_even_means (k : ℕ) :
    cellMean alternatingLeft (2*k+1) = 3 ∧
      cellMean alternatingRight (2*k+1) = 3 := by
  have hs := alternating_left_sum_even (k+1)
  have hN : 2*(k+1) = (2*k+1)+1 := by omega
  rw [hN] at hs
  have hden : (((2*k+1)+1 : ℕ) : ℝ) ≠ 0 := by positivity
  constructor
  · unfold cellMean
    rw [hs]
    push_cast
    field_simp [hden] <;> ring
  · unfold cellMean alternatingRight
    rw [Finset.sum_sub_distrib, hs, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp [hden] <;> ring

theorem ALTERNATING_GRAM_BOUNDARY (N : ℕ) :
    cellMean (fun m => alternatingLeft m*alternatingRight m) N = 0 ∧
    cellMean (fun m => (alternatingLeft m-3)*(alternatingRight m-3)) N = -9 := by
  have hden : ((N+1 : ℕ) : ℝ) ≠ 0 := by positivity
  constructor
  · unfold cellMean
    simp only [(alternating_pointwise _).1, Finset.sum_const_zero, zero_div]
  · unfold cellMean
    simp only [(alternating_pointwise _).2, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    field_simp [hden]

end MasterPackage.WeilWheelSixSharpFrontierV37

#print axioms MasterPackage.WeilWheelSixSharpFrontierV37.WEIL_WHEEL_COVARIANCE_IFF_SPECTRAL_MARGIN
#print axioms MasterPackage.WeilWheelSixSharpFrontierV37.WHEEL_COVARIANCE_ASYMPTOTIC_FLOOR
#print axioms MasterPackage.WeilWheelSixSharpFrontierV37.WHEEL_COVARIANCE_TENDS_NEG_NINE_OF_NOT_TPC
#print axioms MasterPackage.WeilWheelSixSharpFrontierV37.WHEEL_COVARIANCE_NONBOUNDARY_TO_TPC
#print axioms MasterPackage.WeilWheelSixSharpFrontierV37.alternating_even_means
#print axioms MasterPackage.WeilWheelSixSharpFrontierV37.ALTERNATING_GRAM_BOUNDARY
