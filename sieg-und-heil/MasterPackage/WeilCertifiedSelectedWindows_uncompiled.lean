import MasterPackage.SelectedGaugeWindowEdges_uncompiled
import MasterPackage.WeilCertifiedTailV40_uncompiled
import MasterPackage.WeilLogarithmicGapEdges_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.WeilCertifiedSelectedWindows_uncompiled

open SelectedGaugeWindowEdges_uncompiled
open LogarithmicWindowReceiver_uncompiled
open RelativePrimePatternGaps_uncompiled
open WeilCertifiedTailV40
open WeilLogarithmicGapEdges_uncompiled
open LiteralPairGramV35
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.TraceReceiver

/-! UNCOMPILED. Exact selected-window formulation using V40 sound
one-sided tail certificates. The certificate cutoff can vary with X.
Existence of a sound vanishing budget is explicit; no effective rate
or finite numerical implementation of the exact tail is claimed. -/

def SelectedCertifiedTwinWindows (B : ℕ → ℝ) (g : ℕ → ℝ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
    ∃ n M : ℕ, X < n ∧ n ≤ X + selectedWidth g D X ∧
      CertifiedTwinAt B M n

theorem CERTIFIED_SELECTED_WINDOWS_IFF_LITERAL
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) (B : ℕ → ℝ)
    (hB : TailBudgetSound B) (hB0 : Tendsto B atTop (𝓝 0))
    (g : ℕ → ℝ) :
    SelectedCertifiedTwinWindows B g ↔ SelectedGaugeHits (pairPrimeAt 2) g := by
  constructor
  · rintro ⟨D, hD, K, hK⟩
    refine ⟨D, hD, K, ?_⟩
    intro X hX
    obtain ⟨n, M, hn, hnY, hCert⟩ := hK X hX
    have hp := CERTIFIED_TWIN_SOUND hS hW hRH B hB M n hCert
    exact ⟨n, hn, hnY, hp.1, hp.2⟩
  · rintro ⟨D, hD, K, hK⟩
    refine ⟨D, hD, K, ?_⟩
    intro X hX
    obtain ⟨n, hn, hnY, hp⟩ := hK X hX
    obtain ⟨M, hM⟩ := (CERTIFIED_TWIN_EVENTUALLY_COMPLETE
      hS hW hRH B hB0 n ⟨hp.1, hp.2⟩).exists
    exact ⟨n, M, hn, hnY, hM⟩

theorem CERTIFIED_SELECTED_WINDOWS_IFF_LEAST_GAP
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) (B : ℕ → ℝ)
    (hB : TailBudgetSound B) (hB0 : Tendsto B atTop (𝓝 0))
    (m : ℕ) :
    SelectedCertifiedTwinWindows B (logGauge m) ↔
      GaugeLeastGap (pairPrimeAt 2) (logGauge m) :=
  (CERTIFIED_SELECTED_WINDOWS_IFF_LITERAL hS hW hRH B hB hB0 _).trans
    (SELECTED_GAUGE_HITS_IFF_LEAST_GAP _ _ (logGauge_ge_one m))

theorem CERTIFIED_SELECTED_WINDOWS_TO_TPC
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) (B : ℕ → ℝ)
    (hB : TailBudgetSound B) (g : ℕ → ℝ)
    (h : SelectedCertifiedTwinWindows B g) : AttackOnTPC.TwinPrimeConjecture := by
  obtain ⟨D, hD, K, hK⟩ := h
  intro R
  obtain ⟨n, M, hn, _hnY, hp⟩ := hK (max K R) (le_max_left K R)
  exact ⟨n, (le_max_right K R).trans hn.le,
    CERTIFIED_TWIN_SOUND hS hW hRH B hB M n hp⟩

/-- At each fixed window, the sound certificate eventually detects every
actual twin. One common cutoff suffices for the finitely many starts. -/
theorem FINITE_TWIN_SET_EVENTUALLY_CERTIFIED
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) (B : ℕ → ℝ)
    (hB0 : Tendsto B atTop (𝓝 0)) (s : Finset ℕ)
    (hp : ∀ n ∈ s, AttackOnTPC.TwinAt n) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ n ∈ s, CertifiedTwinAt B M n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    simp
  | @insert n s hn ih =>
    obtain ⟨J, hJ⟩ := ih (fun j hj => hp j (Finset.mem_insert_of_mem hj))
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (CERTIFIED_TWIN_EVENTUALLY_COMPLETE hS hW hRH B hB0 n
        (hp n (Finset.mem_insert_self n s)))
    refine ⟨max J N, ?_⟩
    intro M hM j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hN M ((le_max_right J N).trans hM)
    · exact hJ M ((le_max_left J N).trans hM) j hj

/-- The previous full local increment margin is one sufficient route
to certified windows. The reverse equivalence above does not demand it. -/
theorem WEIL_LOCAL_MARGIN_TO_CERTIFIED_CUBIC_WINDOWS
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) (B : ℕ → ℝ)
    (hB : TailBudgetSound B) (hB0 : Tendsto B atTop (𝓝 0))
    (h : WeilPairLocalLogMargin 2) :
    SelectedCertifiedTwinWindows B (logGauge 3) :=
  (CERTIFIED_SELECTED_WINDOWS_IFF_LEAST_GAP hS hW hRH B hB hB0 3).mpr
    (WEIL_TWIN_LOCAL_MARGIN_TO_CUBIC_LOG_GAP hW hRH h)

/-- Exact-tail specialization is mathematical, not an effective algorithm. -/
theorem EXACT_TAIL_CUBIC_WINDOWS_IFF_CUBIC_GAP
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) :
    SelectedCertifiedTwinWindows zeroTail (logGauge 3) ↔
      GaugeLeastGap (pairPrimeAt 2) (logGauge 3) :=
  CERTIFIED_SELECTED_WINDOWS_IFF_LEAST_GAP hS hW hRH zeroTail
    (fun _ => le_rfl) (ZERO_TAIL_TENDS_ZERO hS) 3

end MasterPackage.WeilCertifiedSelectedWindows_uncompiled
