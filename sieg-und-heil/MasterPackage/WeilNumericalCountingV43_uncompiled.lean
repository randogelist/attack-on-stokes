import MasterPackage.WeilNumericalLogGapV42_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.WeilNumericalCountingV43

open WeilLocalNumericalMargin_uncompiled
open WeilLocalThreeHalvesHeight_uncompiled
open WeilQuantitativeHeightV41
open WeilCertifiedTailV40
open LiteralPairGramV35
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.TraceReceiver

/-! UNCOMPILED. Exact finite reconstruction of the prime and twin sets,
not just a positive window maximum. The uniform numerical enclosure is
an explicit input. No arithmetic density law or numerical algorithm is
asserted. -/

def numericalPrimeSet (u : ℕ → ℝ) (X Y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc (X + 1) Y).filter
    (fun n => (3 / 4 : ℝ) < numericalLocalLower u n)

def literalPrimeSet (X Y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc (X + 1) Y).filter Nat.Prime

def numericalTwinSet (u : ℕ → ℝ) (X Y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc (X + 1) Y).filter
    (fun n => (3 / 4 : ℝ) < numericalTwinScore u n)

def literalTwinSet (X Y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc (X + 1) Y).filter (fun n => AttackOnTPC.TwinAt n)

theorem NUMERICAL_PRIME_THRESHOLD_IFF
    (u : ℕ → ℝ) (n : ℕ) (hn : 2 ≤ n)
    (he : |u n - AttackOnTPC.QuarterGap.ratio n| ≤ 1 / 16) :
    (3 / 4 : ℝ) < numericalLocalLower u n ↔ n.Prime := by
  constructor
  · intro h
    apply (AttackOnTPC.QuarterGap.prime_iff_half_lt_ratio hn).mpr
    exact ((by norm_num : (1 / 2 : ℝ) < 3 / 4).trans h).trans_le
      (LOCAL_NUMERICAL_LOWER_SOUND u n he)
  · intro hp
    exact (by norm_num : (3 / 4 : ℝ) < 7 / 8).trans_le
      (LOCAL_NUMERICAL_PRIME_MARGIN u n hp he)

theorem NUMERICAL_TWIN_THRESHOLD_IFF
    (u : ℕ → ℝ) (n : ℕ) (hn : 2 ≤ n)
    (he₁ : |u n - AttackOnTPC.QuarterGap.ratio n| ≤ 1 / 16)
    (he₂ : |u (n + 2) - AttackOnTPC.QuarterGap.ratio (n + 2)| ≤ 1 / 16) :
    (3 / 4 : ℝ) < numericalTwinScore u n ↔ AttackOnTPC.TwinAt n := by
  unfold numericalTwinScore
  rw [lt_min_iff]
  exact and_congr (NUMERICAL_PRIME_THRESHOLD_IFF u n hn he₁)
    (NUMERICAL_PRIME_THRESHOLD_IFF u (n + 2) (by omega) he₂)

theorem NUMERICAL_PRIME_SET_EXACT
    (u : ℕ → ℝ) (X Y : ℕ) (hX : 1 ≤ X)
    (he : ∀ n : ℕ, X < n → n ≤ Y + 2 →
      |u n - AttackOnTPC.QuarterGap.ratio n| ≤ 1 / 16) :
    numericalPrimeSet u X Y = literalPrimeSet X Y := by
  classical
  ext n
  unfold numericalPrimeSet literalPrimeSet
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hn, hu⟩
    have hh := Finset.mem_Icc.mp hn
    exact ⟨hn, (NUMERICAL_PRIME_THRESHOLD_IFF u n (by omega)
      (he n (by omega) (by omega))).mp hu⟩
  · rintro ⟨hn, hp⟩
    have hh := Finset.mem_Icc.mp hn
    exact ⟨hn, (NUMERICAL_PRIME_THRESHOLD_IFF u n (by omega)
      (he n (by omega) (by omega))).mpr hp⟩

theorem NUMERICAL_TWIN_SET_EXACT
    (u : ℕ → ℝ) (X Y : ℕ) (hX : 1 ≤ X)
    (he : ∀ n : ℕ, X < n → n ≤ Y + 2 →
      |u n - AttackOnTPC.QuarterGap.ratio n| ≤ 1 / 16) :
    numericalTwinSet u X Y = literalTwinSet X Y := by
  classical
  ext n
  unfold numericalTwinSet literalTwinSet
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hn, hu⟩
    have hh := Finset.mem_Icc.mp hn
    exact ⟨hn, (NUMERICAL_TWIN_THRESHOLD_IFF u n (by omega)
      (he n (by omega) (by omega)) (he (n + 2) (by omega) (by omega))).mp hu⟩
  · rintro ⟨hn, hp⟩
    have hh := Finset.mem_Icc.mp hn
    exact ⟨hn, (NUMERICAL_TWIN_THRESHOLD_IFF u n (by omega)
      (he n (by omega) (by omega)) (he (n + 2) (by omega) (by omega))).mpr hp⟩

theorem THREE_HALVES_NUMERICAL_SETS_EXACT
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) (C : ℝ) (hC : 0 ≤ C)
    (hCount : ExplicitZeroCountBound C)
    (a X Y : ℕ) (ha : 0 < a) (hScale : 9216 * C ≤ (a : ℝ))
    (haX : a ≤ X) (hX : 5 ≤ X) (hXY : X < Y) (hY : Y ≤ 2 * X)
    (u : ℕ → ℝ) (hNum : LocalNumericalAccuracy a X Y u) :
    numericalPrimeSet u X Y = literalPrimeSet X Y ∧
      numericalTwinSet u X Y = literalTwinSet X Y := by
  have he (n : ℕ) (hnX : X < n) (hnY : n ≤ Y + 2) :=
    LOCAL_NUMERICAL_TOTAL_ERROR hS hW hRH C hC hCount
      a X Y n ha hScale haX hX hXY hY u hNum hnX hnY
  exact ⟨NUMERICAL_PRIME_SET_EXACT u X Y (by omega) he,
    NUMERICAL_TWIN_SET_EXACT u X Y (by omega) he⟩

/-- All weighted observables of the accepted start set are exact.
In particular, unit weights recover counts and log weights recover
the prime-only correlation on this window. -/
theorem NUMERICAL_TWIN_OBSERVABLE_EXACT
    (u w : ℕ → ℝ) (X Y : ℕ) (hX : 1 ≤ X)
    (he : ∀ n : ℕ, X < n → n ≤ Y + 2 →
      |u n - AttackOnTPC.QuarterGap.ratio n| ≤ 1 / 16) :
    (∑ n ∈ numericalTwinSet u X Y, w n) =
      ∑ n ∈ literalTwinSet X Y, w n := by
  rw [NUMERICAL_TWIN_SET_EXACT u X Y hX he]

theorem NUMERICAL_TWIN_COUNT_EXACT
    (u : ℕ → ℝ) (X Y : ℕ) (hX : 1 ≤ X)
    (he : ∀ n : ℕ, X < n → n ≤ Y + 2 →
      |u n - AttackOnTPC.QuarterGap.ratio n| ≤ 1 / 16) :
    (numericalTwinSet u X Y).card = (literalTwinSet X Y).card := by
  rw [NUMERICAL_TWIN_SET_EXACT u X Y hX he]

/-- Independently certified readouts agree on every accepted index. -/
theorem NUMERICAL_TWIN_SETS_INDEPENDENT_OF_READOUT
    (u v : ℕ → ℝ) (X Y : ℕ) (hX : 1 ≤ X)
    (hu : ∀ n : ℕ, X < n → n ≤ Y + 2 →
      |u n - AttackOnTPC.QuarterGap.ratio n| ≤ 1 / 16)
    (hv : ∀ n : ℕ, X < n → n ≤ Y + 2 →
      |v n - AttackOnTPC.QuarterGap.ratio n| ≤ 1 / 16) :
    numericalTwinSet u X Y = numericalTwinSet v X Y :=
  (NUMERICAL_TWIN_SET_EXACT u X Y hX hu).trans
    (NUMERICAL_TWIN_SET_EXACT v X Y hX hv).symm

end MasterPackage.WeilNumericalCountingV43
