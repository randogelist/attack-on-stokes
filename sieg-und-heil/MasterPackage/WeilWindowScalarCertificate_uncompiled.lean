import MasterPackage.WeilCertifiedSelectedWindows_uncompiled
import Mathlib.Data.Finset.Max

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.WeilWindowScalarCertificate_uncompiled

open WeilCertifiedTailV40
open LiteralPairGramV35
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.TraceReceiver

/-! UNCOMPILED. A two-sided quantitative enclosure of the literal ratio
and an attained finite maximum for a twin window. The lower enclosure
always gives sound positive certificates; the common tail accuracy
makes it complete simultaneously at every candidate in the window. -/

theorem LOWER_RATIO_TWO_SIDED
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) (B : ℕ → ℝ) (hB : TailBudgetSound B)
    (M n : ℕ) (hn : 2 ≤ n) :
    0 ≤ AttackOnTPC.QuarterGap.ratio n - lowerRatio B M n ∧
      AttackOnTPC.QuarterGap.ratio n - lowerRatio B M n ≤
        2 * ratioTailFactor n * B M := by
  have hlow := LOWER_RATIO_SOUND hS hW hRH B hB M n hn
  have hscale := mul_le_mul_of_nonneg_left (hB M)
    (ratioTailFactor_nonneg n hn)
  have he := (WEIL_MIDDLE_READOUT_TAIL_BOUND hS M n hn).trans hscale
  rw [WEIL_EXACT_RATIO_READOUT hW hRH n hn] at he
  have hneg := (neg_le_abs (middleReadout M n -
    AttackOnTPC.QuarterGap.ratio n)).trans he
  constructor
  · exact sub_nonneg.mpr hlow
  · unfold lowerRatio
    linarith only [hneg]

def UniformWindowAccuracy (B : ℕ → ℝ) (M Y : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ Y + 2 → 2 * ratioTailFactor n * B M ≤ 1 / 8

theorem PRIME_LOWER_RATIO_GE_SEVEN_EIGHTHS
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) (B : ℕ → ℝ) (hB : TailBudgetSound B)
    (M n : ℕ) (hp : n.Prime)
    (hAcc : 2 * ratioTailFactor n * B M ≤ 1 / 8) :
    (7 / 8 : ℝ) ≤ lowerRatio B M n := by
  have he := (LOWER_RATIO_TWO_SIDED hS hW hRH B hB M n hp.two_le).2
  rw [AttackOnTPC.QuarterGap.ratio_eq_one_of_prime hp] at he
  linarith only [he, hAcc]

def twinLowerScore (B : ℕ → ℝ) (M n : ℕ) : ℝ :=
  min (lowerRatio B M n) (lowerRatio B M (n + 2))

def twinWindowValues (B : ℕ → ℝ) (M X Y : ℕ) : Finset ℝ := by
  classical
  exact insert 0 ((Finset.Icc (X + 1) Y).image (twinLowerScore B M))

theorem twinWindowValues_nonempty (B : ℕ → ℝ) (M X Y : ℕ) :
    (twinWindowValues B M X Y).Nonempty := by
  classical
  unfold twinWindowValues
  exact ⟨0, Finset.mem_insert_self _ _⟩

def twinWindowMax (B : ℕ → ℝ) (M X Y : ℕ) : ℝ :=
  (twinWindowValues B M X Y).max' (twinWindowValues_nonempty B M X Y)

theorem score_le_windowMax
    (B : ℕ → ℝ) (M X Y n : ℕ) (hn : X < n) (hnY : n ≤ Y) :
    twinLowerScore B M n ≤ twinWindowMax B M X Y := by
  classical
  unfold twinWindowMax
  apply Finset.le_max'
  unfold twinWindowValues
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨n, Finset.mem_Icc.mpr ⟨by omega, hnY⟩, rfl⟩)

theorem WINDOW_MAX_GT_HALF_IFF_CERTIFIED
    (B : ℕ → ℝ) (M X Y : ℕ) (hX : 1 ≤ X) :
    (1 / 2 : ℝ) < twinWindowMax B M X Y ↔
      ∃ n : ℕ, X < n ∧ n ≤ Y ∧ CertifiedTwinAt B M n := by
  classical
  constructor
  · intro h
    have hm : twinWindowMax B M X Y ∈ twinWindowValues B M X Y :=
      Finset.max'_mem _ _
    unfold twinWindowValues at hm
    rcases Finset.mem_insert.mp hm with hz | hm
    · linarith only [hz, h]
    · obtain ⟨n, hn, he⟩ := Finset.mem_image.mp hm
      obtain ⟨hnX, hnY⟩ := Finset.mem_Icc.mp hn
      have hs : (1 / 2 : ℝ) < twinLowerScore B M n := by rwa [he]
      have hleft : (1 / 2 : ℝ) < lowerRatio B M n := hs.trans_le (min_le_left (lowerRatio B M n)
        (lowerRatio B M (n + 2)))
      have hright : (1 / 2 : ℝ) < lowerRatio B M (n + 2) := hs.trans_le (min_le_right (lowerRatio B M n)
        (lowerRatio B M (n + 2)))
      exact ⟨n, by omega, hnY, ⟨⟨by omega, hleft⟩, ⟨by omega, hright⟩⟩⟩
  · rintro ⟨n, hn, hnY, hp⟩
    exact (lt_min hp.1.2 hp.2.2).trans_le (score_le_windowMax B M X Y n hn hnY)

theorem WINDOW_MAX_SOUND
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) (B : ℕ → ℝ) (hB : TailBudgetSound B)
    (M X Y : ℕ) (hX : 1 ≤ X)
    (h : (1 / 2 : ℝ) < twinWindowMax B M X Y) :
    ∃ n : ℕ, X < n ∧ n ≤ Y ∧ AttackOnTPC.TwinAt n := by
  obtain ⟨n, hn, hnY, hp⟩ :=
    (WINDOW_MAX_GT_HALF_IFF_CERTIFIED B M X Y hX).mp h
  exact ⟨n, hn, hnY, CERTIFIED_TWIN_SOUND hS hW hRH B hB M n hp⟩

theorem WINDOW_MAX_COMPLETE_WITH_MARGIN
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) (B : ℕ → ℝ) (hB : TailBudgetSound B)
    (M X Y : ℕ) (hAcc : UniformWindowAccuracy B M Y)
    (h : ∃ n : ℕ, X < n ∧ n ≤ Y ∧ AttackOnTPC.TwinAt n) :
    (7 / 8 : ℝ) ≤ twinWindowMax B M X Y := by
  obtain ⟨n, hn, hnY, hp⟩ := h
  have hl := PRIME_LOWER_RATIO_GE_SEVEN_EIGHTHS hS hW hRH B hB M n hp.1
    (hAcc n hp.1.two_le (by omega))
  have hr := PRIME_LOWER_RATIO_GE_SEVEN_EIGHTHS hS hW hRH B hB M (n + 2) hp.2
    (hAcc (n + 2) hp.2.two_le (by omega))
  exact (le_min hl hr).trans (score_le_windowMax B M X Y n hn hnY)

theorem ACCURATE_WINDOW_MAX_GT_THREE_QUARTERS_IFF
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) (B : ℕ → ℝ) (hB : TailBudgetSound B)
    (M X Y : ℕ) (hX : 1 ≤ X) (hAcc : UniformWindowAccuracy B M Y) :
    (3 / 4 : ℝ) < twinWindowMax B M X Y ↔
      ∃ n : ℕ, X < n ∧ n ≤ Y ∧ AttackOnTPC.TwinAt n := by
  constructor
  · intro h
    exact WINDOW_MAX_SOUND hS hW hRH B hB M X Y hX
      ((by norm_num : (1 / 2 : ℝ) < 3 / 4).trans h)
  · intro h
    exact (by norm_num : (3 / 4 : ℝ) < 7 / 8).trans_le
      (WINDOW_MAX_COMPLETE_WITH_MARGIN hS hW hRH B hB M X Y hAcc h)

theorem WINDOW_MAX_NO_TWIN_LE_HALF
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) (B : ℕ → ℝ) (hB : TailBudgetSound B)
    (M X Y : ℕ) (hX : 1 ≤ X)
    (h : ¬ ∃ n : ℕ, X < n ∧ n ≤ Y ∧ AttackOnTPC.TwinAt n) :
    twinWindowMax B M X Y ≤ 1 / 2 := by
  by_contra hn
  exact h (WINDOW_MAX_SOUND hS hW hRH B hB M X Y hX (lt_of_not_ge hn))

/-- Finite upper envelope; it is not asserted to be the sharp supremum. -/
def finiteWindowTailFactor (Y : ℕ) : ℝ :=
  1 + ∑ n ∈ Finset.Icc 2 (Y + 2), ratioTailFactor n

theorem finiteWindowTailFactor_pos (Y : ℕ) : 0 < finiteWindowTailFactor Y := by
  unfold finiteWindowTailFactor
  have hn : 0 ≤ ∑ n ∈ Finset.Icc 2 (Y + 2), ratioTailFactor n :=
    Finset.sum_nonneg (fun n hn => ratioTailFactor_nonneg n (Finset.mem_Icc.mp hn).1)
  linarith only [hn]

theorem ratioTailFactor_le_finiteWindow (Y n : ℕ) (hn : 2 ≤ n) (hnY : n ≤ Y + 2) :
    ratioTailFactor n ≤ finiteWindowTailFactor Y := by
  have hs : ratioTailFactor n ≤ ∑ j ∈ Finset.Icc 2 (Y + 2), ratioTailFactor j :=
    Finset.single_le_sum (fun j hj => ratioTailFactor_nonneg j (Finset.mem_Icc.mp hj).1)
      (Finset.mem_Icc.mpr ⟨hn, hnY⟩)
  unfold finiteWindowTailFactor
  linarith only [hs]

theorem UNIFORM_ACCURACY_OF_FINITE_TAIL_BUDGET
    (B : ℕ → ℝ) (M Y : ℕ) (hB0 : 0 ≤ B M)
    (hSmall : B M ≤ 1 / (16 * finiteWindowTailFactor Y)) :
    UniformWindowAccuracy B M Y := by
  intro n hn hnY
  have hf := finiteWindowTailFactor_pos Y
  have hsum := ratioTailFactor_le_finiteWindow Y n hn hnY
  have h1 := mul_le_mul_of_nonneg_right hsum hB0
  have h2 := (le_div_iff₀ (show 0 < 16 * finiteWindowTailFactor Y by positivity)).mp hSmall
  nlinarith only [h1, h2]

theorem EVERY_FIXED_WINDOW_EVENTUALLY_ACCURATE
    (B : ℕ → ℝ) (hB : TailBudgetSound B)
    (hB0 : Tendsto B atTop (𝓝 0)) (Y : ℕ) :
    ∀ᶠ M : ℕ in atTop, UniformWindowAccuracy B M Y := by
  have hpos : 0 < 1 / (16 * finiteWindowTailFactor Y) := by
    have hf := finiteWindowTailFactor_pos Y
    positivity
  filter_upwards [(tendsto_order.1 hB0).2 _ hpos] with M hM
  exact UNIFORM_ACCURACY_OF_FINITE_TAIL_BUDGET B M Y
    ((zeroTail_nonneg M).trans (hB M)) hM.le

end MasterPackage.WeilWindowScalarCertificate_uncompiled
