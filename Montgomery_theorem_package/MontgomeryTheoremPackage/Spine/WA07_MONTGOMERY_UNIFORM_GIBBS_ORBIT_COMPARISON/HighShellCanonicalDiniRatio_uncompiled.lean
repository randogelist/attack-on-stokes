import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellExactDiniFunctional_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.UpperTerminalIndex_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Canonical first inactive dyadic shell. -/
noncomputable def upperFourthTerminalIndex (Y : ℕ) : ℕ :=
  Nat.find (upperFourthTerminalIndexExists Y)

/-- Every earlier shell is active. -/
theorem upperFourthActive_before_terminal
    (Y : ℕ) {shell : ℕ}
    (hs : shell < upperFourthTerminalIndex Y) :
    upperFourthActive Y shell := by
  unfold upperFourthTerminalIndex
  exact (Nat.find_spec (upperFourthTerminalIndexExists Y)).1 shell hs

/-- The canonical terminal shell itself is inactive. -/
theorem upperFourthTerminalIndex_inactive (Y : ℕ) :
    ¬ upperFourthActive Y (upperFourthTerminalIndex Y) := by
  unfold upperFourthTerminalIndex
  exact (Nat.find_spec (upperFourthTerminalIndexExists Y)).2

/-- Any terminal index satisfying the active-prefix property is the canonical one. -/
theorem upperFourthTerminalIndex_unique
    (Y J : ℕ)
    (hActive : ∀ shell : ℕ, shell < J → upperFourthActive Y shell)
    (hTerminal : ¬ upperFourthActive Y J) :
    J = upperFourthTerminalIndex Y := by
  apply le_antisymm
  · by_contra hnot
    have hlt : upperFourthTerminalIndex Y < J := lt_of_not_ge hnot
    exact (upperFourthTerminalIndex_inactive Y)
      (hActive (upperFourthTerminalIndex Y) hlt)
  · by_contra hnot
    have hlt : J < upperFourthTerminalIndex Y := lt_of_not_ge hnot
    exact hTerminal (upperFourthActive_before_terminal Y hlt)

/-- Canonical positive-part Dini numerator on one log-time block. -/
noncomputable def upperCanonicalDiniNumerator (Y : ℕ) : ℝ :=
  ∑ shell ∈ Finset.range (upperFourthTerminalIndex Y),
    upperCenteredPairDiniCost Y shell

/-- The Dini normalization is strictly positive. -/
theorem upperDiniNormalization_pos (Y : ℕ) :
    0 < upperDiniNormalization Y := by
  unfold upperDiniNormalization upperFourthLogWeight
  have h : 0 < 1 + |Real.log (2 + upperShellHeight Y 0)| := by
    positivity
  positivity

/-- Canonical scalar upper WA07 functional. -/
noncomputable def upperCanonicalDiniRatio (Y : ℕ) : ℝ :=
  upperCanonicalDiniNumerator Y / upperDiniNormalization Y

/--
Scalar form of the exact upper research law:
the canonical normalized Dini cost tends to zero.
-/
def CriticalHighShellCanonicalDiniRatioLaw : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ Y : ℕ, N ≤ Y →
      upperCanonicalDiniRatio Y ≤ ε

/-- Exact pair-Dini law implies the canonical scalar ratio law. -/
theorem exactPairDini_to_canonicalRatio
    (h : CriticalHighShellExactPairDiniLaw) :
    CriticalHighShellCanonicalDiniRatioLaw := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, ?_⟩
  intro Y hY
  have hsum :=
    hN Y (upperFourthTerminalIndex Y) hY
      (fun shell hs => upperFourthActive_before_terminal Y hs)
      (upperFourthTerminalIndex_inactive Y)
  unfold upperCanonicalDiniRatio upperCanonicalDiniNumerator
  exact (div_le_iff₀ (upperDiniNormalization_pos Y)).2 hsum

/-- Canonical scalar ratio law implies the original exact pair-Dini law. -/
theorem canonicalRatio_to_exactPairDini
    (h : CriticalHighShellCanonicalDiniRatioLaw) :
    CriticalHighShellExactPairDiniLaw := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, ?_⟩
  intro Y J hY hActive hTerminal
  have hJ : J = upperFourthTerminalIndex Y :=
    upperFourthTerminalIndex_unique Y J hActive hTerminal
  subst J
  have hratio := hN Y hY
  unfold upperCanonicalDiniRatio upperCanonicalDiniNumerator at hratio
  exact (div_le_iff₀ (upperDiniNormalization_pos Y)).mp hratio

/-- Exact equivalence between the quantified and scalar upper normal forms. -/
theorem canonicalDiniRatio_iff_exactPairDini :
    CriticalHighShellCanonicalDiniRatioLaw ↔
      CriticalHighShellExactPairDiniLaw :=
  ⟨canonicalRatio_to_exactPairDini, exactPairDini_to_canonicalRatio⟩

/-- Research-level semantic alias for the upper manifestation of WA07. -/
abbrev WA07UpperCanonicalScalarResearch : Prop :=
  CriticalHighShellCanonicalDiniRatioLaw

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
