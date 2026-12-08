import MasterPackage.WeilLocalThreeHalvesHeight_uncompiled
import MasterPackage.WeilQuadraticHeightGapCriterion_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.WeilLocalNumericalMargin_uncompiled

open WeilLocalThreeHalvesHeight_uncompiled
open WeilCertifiedTailV40
open WeilQuantitativeHeightV41
open WeilWindowScalarCertificate_uncompiled
open SelectedGaugeWindowEdges_uncompiled
open LogarithmicWindowReceiver_uncompiled
open WeilQuadraticHeightGapCriterion_uncompiled
open LiteralPairGramV35
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.TraceReceiver

/-! UNCOMPILED. A readout with an independently certified uniform
numerical error of 1/32 at the fixed local three-halves height can be
used in place of exact-real evaluation. Subtract 1/16 to account
for BOTH the numerical and spectral truncation errors. No numerical
zero list or archimedean correction algorithm is constructed. -/

def LocalNumericalAccuracy (a X Y : ℕ) (u : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, X < n → n ≤ Y + 2 →
    |u n - middleReadout (localThreeHalvesHeight a Y) n| ≤ 1 / 32

def numericalLocalLower (u : ℕ → ℝ) (n : ℕ) : ℝ := u n - 1 / 16

theorem LOCAL_NUMERICAL_TOTAL_ERROR
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) (C : ℝ) (hC : 0 ≤ C)
    (hCount : ExplicitZeroCountBound C)
    (a X Y n : ℕ) (ha : 0 < a) (hScale : 9216 * C ≤ (a : ℝ))
    (haX : a ≤ X) (hX : 5 ≤ X) (hXY : X < Y) (hY : Y ≤ 2 * X)
    (u : ℕ → ℝ) (hNum : LocalNumericalAccuracy a X Y u)
    (hnX : X < n) (hnY : n ≤ Y + 2) :
    |u n - AttackOnTPC.QuarterGap.ratio n| ≤ 1 / 16 := by
  let M := localThreeHalvesHeight a Y
  have hn : 2 ≤ n := by omega
  have hB := LOGARITHMIC_TAIL_BUDGET_SOUND hS C hCount
  have he := (WEIL_MIDDLE_READOUT_TAIL_BOUND hS M n hn).trans
    (mul_le_mul_of_nonneg_left (hB M) (ratioTailFactor_nonneg n hn))
  have hTail := LOCAL_THREE_HALVES_TAIL_ERROR_LE_THIRTY_SECOND
    hS C hC hCount a X Y n ha hScale haX hX hXY hY hnX hnY
  have hMid : |middleReadout M n - AttackOnTPC.QuarterGap.ratio n| ≤ 1 / 32 := by
    rw [← WEIL_EXACT_RATIO_READOUT hW hRH n hn]
    exact he.trans hTail
  calc
    _ = |(u n - middleReadout M n) +
        (middleReadout M n - AttackOnTPC.QuarterGap.ratio n)| := by
      congr 1
      ring
    _ ≤ |u n - middleReadout M n| +
        |middleReadout M n - AttackOnTPC.QuarterGap.ratio n| := abs_add_le _ _
    _ ≤ (1 / 32 : ℝ) + 1 / 32 := add_le_add (hNum n hnX hnY) hMid
    _ = _ := by norm_num

theorem LOCAL_NUMERICAL_LOWER_SOUND
    (u : ℕ → ℝ) (n : ℕ)
    (he : |u n - AttackOnTPC.QuarterGap.ratio n| ≤ 1 / 16) :
    numericalLocalLower u n ≤ AttackOnTPC.QuarterGap.ratio n := by
  have h := (le_abs_self (u n - AttackOnTPC.QuarterGap.ratio n)).trans he
  unfold numericalLocalLower
  linarith only [h]

theorem LOCAL_NUMERICAL_PRIME_MARGIN
    (u : ℕ → ℝ) (n : ℕ) (hp : n.Prime)
    (he : |u n - AttackOnTPC.QuarterGap.ratio n| ≤ 1 / 16) :
    (7 / 8 : ℝ) ≤ numericalLocalLower u n := by
  have h := (neg_le_abs (u n - AttackOnTPC.QuarterGap.ratio n)).trans he
  rw [AttackOnTPC.QuarterGap.ratio_eq_one_of_prime hp] at h
  unfold numericalLocalLower
  linarith only [h]

/-- Generic maximum, so the numerical approximation need not be
implemented with the exact-real V40 carrier. -/
def numericalTwinScore (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  min (numericalLocalLower u n) (numericalLocalLower u (n + 2))

def numericalWindowValues (u : ℕ → ℝ) (X Y : ℕ) : Finset ℝ := by
  classical
  exact insert 0 ((Finset.Icc (X + 1) Y).image (numericalTwinScore u))

theorem numericalWindowValues_nonempty (u : ℕ → ℝ) (X Y : ℕ) :
    (numericalWindowValues u X Y).Nonempty := by
  classical
  unfold numericalWindowValues
  exact ⟨0, Finset.mem_insert_self _ _⟩

def numericalWindowMax (u : ℕ → ℝ) (X Y : ℕ) : ℝ :=
  (numericalWindowValues u X Y).max' (numericalWindowValues_nonempty u X Y)

theorem numericalTwinScore_le_max (u : ℕ → ℝ) (X Y n : ℕ)
    (hnX : X < n) (hnY : n ≤ Y) :
    numericalTwinScore u n ≤ numericalWindowMax u X Y := by
  classical
  unfold numericalWindowMax
  apply Finset.le_max'
  unfold numericalWindowValues
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨n, Finset.mem_Icc.mpr ⟨by omega, hnY⟩, rfl⟩)

/-- Exact separation under a uniform enclosure of the literal ratio.
The statement is independent of the algorithm used to supply it. -/
theorem NUMERICAL_WINDOW_MAX_EXACT
    (u : ℕ → ℝ) (X Y : ℕ) (hX : 1 ≤ X)
    (he : ∀ n : ℕ, X < n → n ≤ Y + 2 →
      |u n - AttackOnTPC.QuarterGap.ratio n| ≤ 1 / 16) :
    ((3 / 4 : ℝ) < numericalWindowMax u X Y ↔
      ∃ n : ℕ, X < n ∧ n ≤ Y ∧ AttackOnTPC.TwinAt n) ∧
    ((¬ ∃ n : ℕ, X < n ∧ n ≤ Y ∧ AttackOnTPC.TwinAt n) →
      numericalWindowMax u X Y ≤ 1 / 2) := by
  classical
  have hSound : (1 / 2 : ℝ) < numericalWindowMax u X Y →
      ∃ n : ℕ, X < n ∧ n ≤ Y ∧ AttackOnTPC.TwinAt n := by
    intro h
    have hm : numericalWindowMax u X Y ∈ numericalWindowValues u X Y :=
      Finset.max'_mem _ _
    unfold numericalWindowValues at hm
    rcases Finset.mem_insert.mp hm with hz | hm
    · linarith only [hz, h]
    · obtain ⟨n, hn, hEq⟩ := Finset.mem_image.mp hm
      obtain ⟨hnX, hnY⟩ := Finset.mem_Icc.mp hn
      have hn' : X < n := by omega
      have hn2 : 2 ≤ n := by omega
      have hs : (1 / 2 : ℝ) < numericalTwinScore u n := by rwa [hEq]
      have hleft := (hs.trans_le (min_le_left (numericalLocalLower u n)
        (numericalLocalLower u (n + 2)))).trans_le
        (LOCAL_NUMERICAL_LOWER_SOUND u n (he n hn' (by omega)))
      have hright := (hs.trans_le (min_le_right (numericalLocalLower u n)
        (numericalLocalLower u (n + 2)))).trans_le
        (LOCAL_NUMERICAL_LOWER_SOUND u (n + 2) (he (n + 2) (by omega) (by omega)))
      exact ⟨n, hn', hnY,
        (AttackOnTPC.QuarterGap.prime_iff_half_lt_ratio hn2).mpr hleft,
        (AttackOnTPC.QuarterGap.prime_iff_half_lt_ratio (by omega)).mpr hright⟩
  constructor
  · constructor
    · intro h
      exact hSound ((by norm_num : (1 / 2 : ℝ) < 3 / 4).trans h)
    · rintro ⟨n, hn, hnY, hp⟩
      have hleft := LOCAL_NUMERICAL_PRIME_MARGIN u n hp.1 (he n hn (by omega))
      have hright := LOCAL_NUMERICAL_PRIME_MARGIN u (n + 2) hp.2
        (he (n + 2) (by omega) (by omega))
      have hscore : (7 / 8 : ℝ) ≤ numericalTwinScore u n := le_min hleft hright
      exact (by norm_num : (3 / 4 : ℝ) < 7 / 8).trans_le
        (hscore.trans (numericalTwinScore_le_max u X Y n hn hnY))
  · intro hn
    by_contra h
    exact hn (hSound (lt_of_not_ge h))

/-- A uniform numerical error certificate at the predetermined height
now suffices for both positive and negative window answers. -/
theorem THREE_HALVES_NUMERICAL_WINDOW_EXACT
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) (C : ℝ) (hC : 0 ≤ C)
    (hCount : ExplicitZeroCountBound C)
    (a X Y : ℕ) (ha : 0 < a) (hScale : 9216 * C ≤ (a : ℝ))
    (haX : a ≤ X) (hX : 5 ≤ X) (hXY : X < Y) (hY : Y ≤ 2 * X)
    (u : ℕ → ℝ) (hNum : LocalNumericalAccuracy a X Y u) :
    ((3 / 4 : ℝ) < numericalWindowMax u X Y ↔
      ∃ n : ℕ, X < n ∧ n ≤ Y ∧ AttackOnTPC.TwinAt n) ∧
    ((¬ ∃ n : ℕ, X < n ∧ n ≤ Y ∧ AttackOnTPC.TwinAt n) →
      numericalWindowMax u X Y ≤ 1 / 2) :=
  NUMERICAL_WINDOW_MAX_EXACT u X Y (by omega)
    (fun n hnX hnY => LOCAL_NUMERICAL_TOTAL_ERROR hS hW hRH C hC hCount
      a X Y n ha hScale haX hX hXY hY u hNum hnX hnY)

end MasterPackage.WeilLocalNumericalMargin_uncompiled
