import MasterPackage.WeilTwoPointMarginAtlasV36_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.WeilWheelSixCovarianceV37

open LiteralPairGramV35
open WeilTwoPointGramV36
open WeilTwoPointMarginAtlasV36
open AttackOnTPC.TraceReceiver
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.SignedMinorArc
open LanglandsAssembly
open LanglandsAssembly.AHVRPNTSharpCutoff

/-!
# V37: local wheel centered spectral covariance

For twin starts above 3 the only possible residue class mod 6 is 5.
For an exact ratio reconstruction the prime gate gives the literal
prime-only Chebyshev coefficient.

On the first M wheel cells let a(m)=theta(6m+5), b(m)=theta(6m+7).
The two first moments tend to 3 by the fixed-modulus PNT in arithmetic
progressions. Its exact formal specialization remains a classical
provider, explicitly named WheelSixFirstMoments below.

The centered product K(M) has exact expansion
  mean(a*b) = 9 + K(M) + 3(mean(a)-3) + 3(mean(b)-3)
for M>0. Thus the positive pair margin is equivalent to a cofinal
strict covariance margin above -9. No assertion that this margin
follows from the one-point means is made.

The normalization is M (number of wheel cells), not the integer cutoff
6M. The finite exceptional pair (3,5) contributes exactly log(3)log(5)
to the start-cutoff log mass at 6M for M>0.

Prepared, uncompiled source. No additional axiom declarations.
-/

attribute [local instance] Classical.propDecidable

def primeOnlyReadout (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  primeGate A n * Real.log (n : ℝ)

theorem primeOnlyReadout_eq
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (n : ℕ) :
    primeOnlyReadout A n = if n.Prime then Real.log (n : ℝ) else 0 := by
  unfold primeOnlyReadout
  rw [gate_eq_primeIndicator A hA n]
  by_cases hp : n.Prime <;> simp [hp]

theorem primeOnlyReadout_nonneg
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (n : ℕ) :
    0 ≤ primeOnlyReadout A n := by
  rw [primeOnlyReadout_eq A hA]
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

def leftCell (A : ℕ → ℝ) (m : ℕ) : ℝ :=
  primeOnlyReadout A (6*m+5)

def rightCell (A : ℕ → ℝ) (m : ℕ) : ℝ :=
  primeOnlyReadout A (6*m+7)

/-- Inclusive number of cells is N+1, so division by zero never occurs. -/
def cellMean (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ m ∈ Finset.range (N+1), f m) / ((N+1 : ℕ) : ℝ)

def wheelProductMean (A : ℕ → ℝ) (N : ℕ) : ℝ :=
  cellMean (fun m => leftCell A m * rightCell A m) N

def wheelCenteredCovariance (A : ℕ → ℝ) (N : ℕ) : ℝ :=
  cellMean (fun m => (leftCell A m-3)*(rightCell A m-3)) N

/-- Literal first-moment input. Classically this is PNT in the two fixed
    reduced residue classes 5 and 1 modulo 6, after exact reconstruction.
    It is not a consequence of merely having an arbitrary ratio sequence. -/
def WheelSixFirstMoments (A : ℕ → ℝ) : Prop :=
  Tendsto (cellMean (leftCell A)) atTop (𝓝 (3 : ℝ)) ∧
  Tendsto (cellMean (rightCell A)) atTop (𝓝 (3 : ℝ))

/-- The arithmetic PNT-AP statements on the literal prime-log sequences. -/
def LiteralModSixPrimeLogMeans : Prop :=
  Tendsto (cellMean (fun m =>
    if (6*m+5).Prime then Real.log (6*m+5 : ℕ) else 0))
    atTop (𝓝 (3 : ℝ)) ∧
  Tendsto (cellMean (fun m =>
    if (6*m+7).Prime then Real.log (6*m+7 : ℕ) else 0))
    atTop (𝓝 (3 : ℝ))

theorem WHEEL_FIRST_MOMENTS_IFF_LITERAL_AP
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    WheelSixFirstMoments A ↔ LiteralModSixPrimeLogMeans := by
  have hl : leftCell A = fun m =>
      if (6*m+5).Prime then Real.log (6*m+5 : ℕ) else 0 := by
    funext m
    exact primeOnlyReadout_eq A hA (6*m+5)
  have hr : rightCell A = fun m =>
      if (6*m+7).Prime then Real.log (6*m+7 : ℕ) else 0 := by
    funext m
    exact primeOnlyReadout_eq A hA (6*m+7)
  unfold WheelSixFirstMoments LiteralModSixPrimeLogMeans
  rw [hl, hr]

/-- Generic real finite centering, with no arithmetic assumption. -/
theorem cellMean_centering (f g : ℕ → ℝ) (N : ℕ) :
    cellMean (fun m => (f m-3)*(g m-3)) N =
      cellMean (fun m => f m*g m) N -
        3*cellMean f N - 3*cellMean g N + 9 := by
  have he (m : ℕ) :
      (f m-3)*(g m-3) = f m*g m - 3*f m - 3*g m + 9 := by ring
  have hN : ((N+1 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold cellMean
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hN]

theorem WHEEL_PRODUCT_CENTERING_IDENTITY (A : ℕ → ℝ) (N : ℕ) :
    wheelProductMean A N =
      wheelCenteredCovariance A N + 9 +
        3*(cellMean (leftCell A) N-3) +
        3*(cellMean (rightCell A) N-3) := by
  have h := cellMean_centering (leftCell A) (rightCell A) N
  change wheelCenteredCovariance A N =
    wheelProductMean A N - 3*cellMean (leftCell A) N -
      3*cellMean (rightCell A) N + 9 at h
  linarith

/-- All one-point corrections vanish under just the two literal means. -/
theorem WHEEL_CENTERING_ERROR_VANISHES
    (A : ℕ → ℝ) (h : WheelSixFirstMoments A) :
    Tendsto (fun N => wheelProductMean A N -
      (wheelCenteredCovariance A N + 9)) atTop (𝓝 0) := by
  have he : (fun N => wheelProductMean A N -
      (wheelCenteredCovariance A N + 9)) =
    fun N => 3*(cellMean (leftCell A) N-3) +
      3*(cellMean (rightCell A) N-3) := by
    funext N
    rw [WHEEL_PRODUCT_CENTERING_IDENTITY A N]
    ring
  rw [he]
  have hl := (h.1.sub (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => (3 : ℝ)) atTop (𝓝 3))).const_mul (3 : ℝ)
  have hr := (h.2.sub (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => (3 : ℝ)) atTop (𝓝 3))).const_mul (3 : ℝ)
  simpa only [sub_self, mul_zero, add_zero] using hl.add hr

/-- Strict cofinal lower covariance bound above -9. -/
def WheelSixCovarianceMargin (A : ℕ → ℝ) : Prop :=
  CofinalPositive (fun N => wheelCenteredCovariance A N + 9)

theorem WHEEL_COVARIANCE_MARGIN_IFF_PRODUCT_MARGIN
    (A : ℕ → ℝ) (h : WheelSixFirstMoments A) :
    WheelSixCovarianceMargin A ↔ CofinalPositive (wheelProductMean A) := by
  have he := WHEEL_CENTERING_ERROR_VANISHES A h
  constructor
  · intro hm
    apply cofinalPositive_of_vanishing_difference hm
    simpa only [neg_sub, neg_zero] using he.neg
  · intro hm
    exact cofinalPositive_of_vanishing_difference hm he

/-- A genuine twin start is 3 or is 5 modulo 6. -/
theorem twin_start_mod_six {n : ℕ} (ht : AttackOnTPC.TwinAt n) :
    n = 3 ∨ n % 6 = 5 := by
  by_cases h3 : n = 3
  · exact Or.inl h3
  · right
    have h2 : n ≠ 2 := by
      intro he
      subst n
      exact (by decide : ¬ Nat.Prime 4) ht.2
    have hn : 3 < n := by
      have := ht.1.two_le
      omega
    have hn2 : ¬ 2 ∣ n := by
      intro hd
      rcases (Nat.dvd_prime ht.1).mp hd with hh | hh
      · omega
      · omega
    have hn3 : ¬ 3 ∣ n := by
      intro hd
      rcases (Nat.dvd_prime ht.1).mp hd with hh | hh
      · omega
      · omega
    have hshift3 : ¬ 3 ∣ n+2 := by
      intro hd
      rcases (Nat.dvd_prime ht.2).mp hd with hh | hh
      · omega
      · omega
    rw [Nat.dvd_iff_mod_eq_zero] at hn2 hn3 hshift3
    have hnmod2 : n % 2 = 1 := by
      have hlt := Nat.mod_lt n (by decide : 0 < 2)
      omega
    have hnmod3not1 : n % 3 ≠ 1 := by
      intro h1
      apply hshift3
      rw [Nat.add_mod, h1]
      decide
    have hnmod3 : n % 3 = 2 := by
      have hlt := Nat.mod_lt n (by decide : 0 < 3)
      omega
    have hr2 : (n % 6) % 2 = n % 2 :=
      Nat.mod_mod_of_dvd n (by decide : 2 ∣ 6)
    have hr3 : (n % 6) % 3 = n % 3 :=
      Nat.mod_mod_of_dvd n (by decide : 3 ∣ 6)
    have hrlt := Nat.mod_lt n (by decide : 0 < 6)
    omega

/-- Product of two exact readouts is the literal logarithmic pair summand. -/
theorem primeOnly_pair_eq (A : ℕ → ℝ) (hA : ExactRatioReadout A) (n : ℕ) :
    primeOnlyReadout A n * primeOnlyReadout A (n+2) =
      if pairPrimeAt 2 n then
        Real.log (n : ℝ) * Real.log (n+2 : ℕ) else 0 := by
  rw [primeOnlyReadout_eq A hA n, primeOnlyReadout_eq A hA (n+2)]
  by_cases h1 : n.Prime <;> by_cases h2 : (n+2).Prime <;>
    simp [pairPrimeAt, h1, h2]

def twinLogSummand (n : ℕ) : ℝ :=
  if pairPrimeAt 2 n then Real.log (n : ℝ)*Real.log (n+2 : ℕ) else 0

def exceptionalTwinMass : ℝ := Real.log 3 * Real.log 5

theorem twinLogSummand_three :
    twinLogSummand 3 = exceptionalTwinMass := by
  have hp : pairPrimeAt 2 3 := ⟨by decide, by decide⟩
  simp [twinLogSummand, hp, exceptionalTwinMass]

/-- Exact wheel decomposition including the exceptional twin start 3. -/
theorem WHEEL_SIX_EXACT_LOG_MASS
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (N : ℕ) :
    pairPrimeLogMass 2 (6*(N+1)) =
      exceptionalTwinMass + ((N+1 : ℕ) : ℝ)*wheelProductMean A N := by
  classical
  let M := N+1
  let F : ℕ → ℕ := fun m => 6*m+5
  let S := (Finset.range M).image F
  have hF : Function.Injective F := by
    intro a b hab
    dsimp [F] at hab
    omega
  have h3 : 3 ∉ S := by
    intro hm
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hm
    dsimp [F] at hm
    omega
  have hsub : insert 3 S ⊆ Finset.Icc 1 (6*M) := by
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    · exact Finset.mem_Icc.mpr ⟨by decide, by dsimp [M]; omega⟩
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
      have hm' := Finset.mem_range.mp hm
      exact Finset.mem_Icc.mpr ⟨by dsimp [F]; omega, by dsimp [F]; omega⟩
  have hzero (n : ℕ) (hn : n ∈ Finset.Icc 1 (6*M))
      (hnot : n ∉ insert 3 S) : twinLogSummand n = 0 := by
    by_cases hp : pairPrimeAt 2 n
    · exfalso
      have ht : AttackOnTPC.TwinAt n := hp
      rcases twin_start_mod_six ht with h | h
      · exact hnot (Finset.mem_insert.mpr (Or.inl h))
      · apply hnot
        apply Finset.mem_insert.mpr
        right
        apply Finset.mem_image.mpr
        refine ⟨n/6, Finset.mem_range.mpr ?_, ?_⟩
        · have hb := (Finset.mem_Icc.mp hn).2
          omega
        · dsimp [F]
          omega
    · simp [twinLogSummand, hp]
  have hsum : (∑ n ∈ insert 3 S, twinLogSummand n) =
      ∑ n ∈ Finset.Icc 1 (6*M), twinLogSummand n :=
    Finset.sum_subset hsub hzero
  have hcell (m : ℕ) :
      twinLogSummand (F m) = leftCell A m * rightCell A m := by
    have he : F m+2 = 6*m+7 := by dsimp [F]; omega
    rw [show leftCell A m * rightCell A m =
      primeOnlyReadout A (F m)*primeOnlyReadout A (F m+2) by
        simp [leftCell, rightCell, F, he]]
    exact (primeOnly_pair_eq A hA (F m)).symm
  have hden : (M : ℝ) ≠ 0 := by dsimp [M]; positivity
  calc
    pairPrimeLogMass 2 (6*(N+1)) =
      ∑ n ∈ Finset.Icc 1 (6*M), twinLogSummand n := rfl
    _ = ∑ n ∈ insert 3 S, twinLogSummand n := hsum.symm
    _ = exceptionalTwinMass + ∑ n ∈ S, twinLogSummand n := by
      rw [Finset.sum_insert h3, twinLogSummand_three]
    _ = exceptionalTwinMass +
        ∑ m ∈ Finset.range M, leftCell A m * rightCell A m := by
      dsimp [S]
      rw [Finset.sum_image hF.injOn]
      congr 1
      exact Finset.sum_congr rfl (fun m _ => hcell m)
    _ = _ := by
      unfold wheelProductMean cellMean
      change exceptionalTwinMass +
          (∑ m ∈ Finset.range M, leftCell A m * rightCell A m) =
        exceptionalTwinMass + (M : ℝ) *
          ((∑ m ∈ Finset.range M, leftCell A m * rightCell A m)/(M : ℝ))
      field_simp [hden]

theorem exceptionalTwinMass_nonneg : 0 ≤ exceptionalTwinMass := by
  unfold exceptionalTwinMass
  positivity

theorem wheelProductMargin_to_primeLogMargin
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (h : CofinalPositive (wheelProductMean A)) :
    CofinalPositive (fun X => pairPrimeLogMass 2 X / (X : ℝ)) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c/6, by positivity, ?_⟩
  intro R
  obtain ⟨N, hN, _, hC⟩ := h R
  let X := 6*(N+1)
  have hM : 0 < ((N+1 : ℕ) : ℝ) := by positivity
  have hX : 0 < (X : ℝ) := by dsimp [X]; positivity
  refine ⟨X, by dsimp [X]; omega, by dsimp [X]; omega,
    (lt_div_iff₀ hX).2 ?_⟩
  change c/6*(X : ℝ) < pairPrimeLogMass 2 (6*(N+1))
  rw [WHEEL_SIX_EXACT_LOG_MASS A hA N]
  have hmul := mul_lt_mul_of_pos_left hC hM
  have hXe : (X : ℝ) = 6*((N+1 : ℕ) : ℝ) := by dsimp [X]; push_cast; ring
  rw [hXe]
  nlinarith only [hmul, exceptionalTwinMass_nonneg]

/-- The covariance condition gives the old positive linear twin correlation. -/
theorem WHEEL_COVARIANCE_TO_POSITIVE_LINEAR_CORRELATION
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (hMeans : WheelSixFirstMoments A) (hCov : WheelSixCovarianceMargin A) :
    PositiveLinearCorrelation A :=
  (PRIME_LOG_MARGIN_IFF_POSITIVE_LINEAR_CORRELATION A hA).mp
    (wheelProductMargin_to_primeLogMargin A hA
      ((WHEEL_COVARIANCE_MARGIN_IFF_PRODUCT_MARGIN A hMeans).mp hCov))

theorem WHEEL_COVARIANCE_TO_TPC
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (hMeans : WheelSixFirstMoments A) (hCov : WheelSixCovarianceMargin A) :
    AttackOnTPC.TwinPrimeConjecture :=
  TPC_OF_POSITIVE_LINEAR_CORRELATION A hA
    (WHEEL_COVARIANCE_TO_POSITIVE_LINEAR_CORRELATION A hA hMeans hCov)

/-- Literal spectral endpoint using the existing Weil reconstruction. -/
theorem WEIL_WHEEL_COVARIANCE_TO_TPC
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (hAP : LiteralModSixPrimeLogMeans)
    (hCov : WheelSixCovarianceMargin weilReadout) :
    AttackOnTPC.TwinPrimeConjecture := by
  have hA := WEIL_EXACT_RATIO_READOUT hW hRH
  exact WHEEL_COVARIANCE_TO_TPC weilReadout hA
    ((WHEEL_FIRST_MOMENTS_IFF_LITERAL_AP weilReadout hA).mpr hAP) hCov

/-- Uniformly bounding the negative centered contribution away from 9
    is a sufficient one-sided estimate; no upper bound on covariance
    and no exact Hardy--Littlewood constant is required. -/
theorem WEIL_WHEEL_COVARIANCE_EVENTUAL_LOWER_TO_TPC
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (hAP : LiteralModSixPrimeLogMeans)
    (δ : ℝ) (hδ : 0 < δ)
    (hLower : ∀ᶠ N : ℕ in atTop,
      -9+δ ≤ wheelCenteredCovariance weilReadout N) :
    AttackOnTPC.TwinPrimeConjecture := by
  apply WEIL_WHEEL_COVARIANCE_TO_TPC hW hRH hAP
  obtain ⟨K, hK⟩ := eventually_atTop.mp hLower
  refine ⟨δ/2, by positivity, ?_⟩
  intro R
  let N := max R (max K 1)
  have hN : K ≤ N := (le_max_left K 1).trans (le_max_right R _)
  have hNp : 0 < N := by dsimp [N]; omega
  exact ⟨N, le_max_left _ _, hNp, by linarith [hK N hN]⟩

end MasterPackage.WeilWheelSixCovarianceV37

#print axioms MasterPackage.WeilWheelSixCovarianceV37.WHEEL_FIRST_MOMENTS_IFF_LITERAL_AP
#print axioms MasterPackage.WeilWheelSixCovarianceV37.WHEEL_PRODUCT_CENTERING_IDENTITY
#print axioms MasterPackage.WeilWheelSixCovarianceV37.WHEEL_CENTERING_ERROR_VANISHES
#print axioms MasterPackage.WeilWheelSixCovarianceV37.WHEEL_COVARIANCE_MARGIN_IFF_PRODUCT_MARGIN
#print axioms MasterPackage.WeilWheelSixCovarianceV37.twin_start_mod_six
#print axioms MasterPackage.WeilWheelSixCovarianceV37.WHEEL_SIX_EXACT_LOG_MASS
#print axioms MasterPackage.WeilWheelSixCovarianceV37.WEIL_WHEEL_COVARIANCE_TO_TPC
#print axioms MasterPackage.WeilWheelSixCovarianceV37.WEIL_WHEEL_COVARIANCE_EVENTUAL_LOWER_TO_TPC
