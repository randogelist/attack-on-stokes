import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A cofinal budget from a normalized content-recovery rate

This independent scalar edge retains the exact readout C = a * t + e.
An eventual upper asymptotic a <= alpha + epsilon, an upper error tending
to zero, and one cofinal supply 0 <= t <= w imply a cofinal strict cost
margin whenever alpha * w < A.

The zeta-seven specialization uses alpha = 333/400 and A = 25493/72000.
It names t(k) = log(q(k)) * (1 - eta(k)), but does not identify q or eta
with actual determinant data. That identification and the raw-cost/error
providers remain explicit hypotheses of any later actual-moment bridge.

The hypotheses are written with eventual/cofinal quantifiers. This avoids
assuming a global bound on an unbounded recovery sequence or replacing a
relative asymptotic by an unjustified additive error.

Prepared for Lean 4.33.0 and Mathlib revision
db584cd6d46c92f209a44c0f1c829460d327499d.
Evidence: source preparation and static inspection only.
-/

set_option autoImplicit false
noncomputable section

namespace Zeta7Spine.RecoveryRateBudget

/-- The finite scalar estimate behind the asymptotic transfer. Only the
selected recovery value is bounded; no global bound on the sequence is
required. -/
theorem cost_le_of_recovery_bounds
    {C a t e α ε w : ℝ}
    (hreadout : C = a * t + e)
    (ha : a ≤ α + ε) (he : e ≤ ε)
    (ht : 0 ≤ t) (htw : t ≤ w) (hαε : 0 ≤ α + ε) :
    C ≤ α * w + ε * (w + 1) := by
  have hmul₁ : a * t ≤ (α + ε) * t :=
    mul_le_mul_of_nonneg_right ha ht
  have hmul₂ : (α + ε) * t ≤ (α + ε) * w :=
    mul_le_mul_of_nonneg_left htw hαε
  nlinarith only [hreadout, hmul₁, hmul₂, he]

/-- An exact eventual readout and upper-asymptotic providers transfer a
cofinal bounded nonnegative recovery defect to a strict cost margin.
All intersections here involve one cofinal supply and eventual bounds. -/
theorem cofinal_cost_margin
    (a t e C : ℕ → ℝ) (α A w : ℝ)
    (hα : 0 ≤ α) (hw : 0 ≤ w) (hgap : α * w < A)
    (hmult : ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k → a k ≤ α + ε)
    (herror : ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k → e k ≤ ε)
    (hreadout : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      C k = a k * t k + e k)
    (hrecovery : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
      0 ≤ t k ∧ t k ≤ w) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ C k ≤ A - δ := by
  let δ : ℝ := (A - α * w) / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith only [hgap]
  have hw₁ : 0 < w + 1 := by linarith only [hw]
  let ε : ℝ := δ / (w + 1)
  have hε : 0 < ε := div_pos hδ hw₁
  have hε_mul : ε * (w + 1) = δ := by
    dsimp [ε]
    exact div_mul_cancel₀ δ hw₁.ne'
  have hαε : 0 ≤ α + ε := by linarith only [hα, hε]
  have htarget : α * w + ε * (w + 1) ≤ A - δ := by
    rw [hε_mul]
    dsimp [δ]
    linarith
  obtain ⟨Na, hNa⟩ := hmult ε hε
  obtain ⟨Ne, hNe⟩ := herror ε hε
  obtain ⟨Nr, hNr⟩ := hreadout
  refine ⟨δ, hδ, ?_⟩
  intro N
  obtain ⟨k, hk, htk, htw⟩ :=
    hrecovery (max N (max Nr (max Na Ne)))
  have hN_k : N ≤ k :=
    (le_max_left N (max Nr (max Na Ne))).trans hk
  have hrest_k : max Nr (max Na Ne) ≤ k :=
    (le_max_right N (max Nr (max Na Ne))).trans hk
  have hNr_k : Nr ≤ k := (le_max_left Nr (max Na Ne)).trans hrest_k
  have herrors_k : max Na Ne ≤ k :=
    (le_max_right Nr (max Na Ne)).trans hrest_k
  have hNa_k : Na ≤ k := (le_max_left Na Ne).trans herrors_k
  have hNe_k : Ne ≤ k := (le_max_right Na Ne).trans herrors_k
  have hcost : C k ≤ α * w + ε * (w + 1) :=
    cost_le_of_recovery_bounds
      (hNr k hNr_k) (hNa k hNa_k) (hNe k hNe_k)
      htk htw hαε
  exact ⟨k, hN_k, hcost.trans htarget⟩

/-- The arithmetic recovery expression used in the paper frontier.
Naming this expression does not supply an identification with actual
determinant content. -/
def recoveryDefect (q : ℕ → ℕ) (eta : ℕ → ℝ) (k : ℕ) : ℝ :=
  Real.log (q k : ℝ) * (1 - eta k)

/-- Exact rational conversion from the recovery threshold to the retained
small-prime allowance. -/
theorem zeta7_recovery_threshold (w : ℝ)
    (hw : w < (25493 : ℝ) / 59940) :
    (333 : ℝ) / 400 * w < (25493 : ℝ) / 72000 := by
  calc
    (333 : ℝ) / 400 * w <
        (333 : ℝ) / 400 * ((25493 : ℝ) / 59940) :=
      mul_lt_mul_of_pos_left hw (by norm_num)
    _ = (25493 : ℝ) / 72000 := by norm_num

/-- The new zeta-seven recovery threshold supplies a cofinal strict
normalized-cost budget, conditional on the actual readout and asymptotic
providers. The cost C remains explicit and is not silently identified
with a canonical denominator. -/
theorem cofinal_zeta7_cost_margin_of_recovery
    (q : ℕ → ℕ) (eta a e C : ℕ → ℝ) (w : ℝ)
    (hw : 0 ≤ w) (hwlt : w < (25493 : ℝ) / 59940)
    (hmult : ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        a k ≤ (333 : ℝ) / 400 + ε)
    (herror : ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k → e k ≤ ε)
    (hreadout : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      C k = a k * recoveryDefect q eta k + e k)
    (hrecovery : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
      0 ≤ recoveryDefect q eta k ∧ recoveryDefect q eta k ≤ w) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
        C k ≤ (25493 : ℝ) / 72000 - δ := by
  exact cofinal_cost_margin
    a (recoveryDefect q eta) e C
    ((333 : ℝ) / 400) ((25493 : ℝ) / 72000) w
    (by norm_num) hw (zeta7_recovery_threshold w hwlt)
    hmult herror hreadout hrecovery

end Zeta7Spine.RecoveryRateBudget
