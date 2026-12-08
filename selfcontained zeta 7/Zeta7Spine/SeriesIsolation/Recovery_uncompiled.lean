import Zeta7Spine.CofinalLogMargin
import Zeta7Spine.RecoveryRateBudget
import Zeta7Spine.PolynomialBridge
import Zeta7Spine.SeriesIsolation.Moment_uncompiled
import Zeta7Spine.SeriesIsolation.Value_uncompiled
import Mathlib.Tactic.Ring

/-!
# Parallel series-only recovery candidate

The original B11 proof is retained with the target instantiated at the real
Dirichlet series. Old comments describe the historical source; no historical
receipt applies to this candidate. See the separate standard identification.

# Conditional actual-zeta closure through the general content margin

The new scalar prerequisites were published at
3bb9990a327dea41e41aeb8d1b65718b4531193c, read back exactly, and submitted
in the paired scheduler publication
9a2cd21fcfdde3230ae01e8f8daba3b767863f31 before this bridge was constructed.
Their native results are not inferred from that source/submission gate.

The first layer converts the normalized actual small-factor readout into
a cofinal logarithmic margin, selecting positive indices before multiplying
by k^2. The second layer composes that margin with analytic decay and the
integer-polynomial lattice. The final layer constructs the canonically
cleared polynomial from the finite Bernoulli/residue moment data and fixes
the target to Mathlib's actual zeta-seven value.

The analytic arbitrary-slack bound at 25493/72000 is an explicit provider;
it is not inferred from the older fixed-loss square-budget endpoint. The
q, eta, multiplier, and error sequences are tied to the canonical small
factor through the eventual normalized readout. Their further identification
with the retained selector and actual determinant content remains a provider
obligation. This file supplies no AHVR theorem, prime-cost asymptotic,
cofinal recovery construction, research axiom, or unconditional irrationality.

Prepared for Lean 4.33.0 and Mathlib revision
db584cd6d46c92f209a44c0f1c829460d327499d.
Evidence: source preparation and static inspection only.
-/

set_option autoImplicit false
noncomputable section

open Polynomial

namespace Zeta7Spine.SeriesIsolation.Recovery

/-- Convert the normalized small-factor cost to an actual logarithmic
budget. The cofinal index is chosen at least one, so multiplication by
its squared real value preserves the inequality. -/
theorem cofinal_log_budget_of_normalized_recovery
    (Lsmall q : ℕ → ℕ) (eta a e : ℕ → ℝ) (w : ℝ)
    (hw : 0 ≤ w) (hwlt : w < (25493 : ℝ) / 59940)
    (hmult : ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        a k ≤ (333 : ℝ) / 400 + ε)
    (herror : ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k → e k ≤ ε)
    (hreadout : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      Real.log (Lsmall k : ℝ) / (k : ℝ) ^ (2 : ℕ) =
        a k * RecoveryRateBudget.recoveryDefect q eta k + e k)
    (hrecovery : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
      0 ≤ RecoveryRateBudget.recoveryDefect q eta k ∧
        RecoveryRateBudget.recoveryDefect q eta k ≤ w) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
        Real.log (Lsmall k : ℝ) ≤
          ((25493 : ℝ) / 72000 - δ) * (k : ℝ) ^ (2 : ℕ) := by
  obtain ⟨δ, hδ, hcost⟩ :=
    RecoveryRateBudget.cofinal_zeta7_cost_margin_of_recovery
      q eta a e
      (fun k : ℕ => Real.log (Lsmall k : ℝ) / (k : ℝ) ^ (2 : ℕ))
      w hw hwlt hmult herror hreadout hrecovery
  refine ⟨δ, hδ, ?_⟩
  intro N
  obtain ⟨k, hk, hcost_k⟩ := hcost (max N 1)
  have hN_k : N ≤ k := (le_max_left N 1).trans hk
  have h1_k : 1 ≤ k := (le_max_right N 1).trans hk
  have hk_pos : 0 < k := zero_lt_one.trans_le h1_k
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hsquare : (0 : ℝ) < (k : ℝ) ^ (2 : ℕ) :=
    pow_pos hk_real 2
  exact ⟨k, hN_k, (div_le_iff₀ hsquare).mp hcost_k⟩

/-- Generic polynomial receiver for the new recovery threshold. All
analytic, exact-readout, and cofinal arithmetic inputs remain explicit;
no square-budget restriction occurs in this implication. -/
theorem irrational_of_recovery_rate
    (x : ℝ) (P : ℕ → ℤ[X]) (f : ℕ → ℝ)
    (Lsmall q : ℕ → ℕ) (eta a e : ℕ → ℝ) (w : ℝ)
    (hdegree : ∀ k : ℕ, (P k).natDegree ≤ k)
    (hf : ∀ k : ℕ, 0 < f k)
    (hLsmall : ∀ k : ℕ, 0 < Lsmall k)
    (heval : ∀ k : ℕ,
      PolynomialLattice.realEval (P k) x = f k * (Lsmall k : ℝ))
    (hanalytic : ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        Real.log (f k) ≤
          -((25493 : ℝ) / 72000 - ε) * (k : ℝ) ^ (2 : ℕ))
    (hw : 0 ≤ w) (hwlt : w < (25493 : ℝ) / 59940)
    (hmult : ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        a k ≤ (333 : ℝ) / 400 + ε)
    (herror : ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k → e k ≤ ε)
    (hreadout : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      Real.log (Lsmall k : ℝ) / (k : ℝ) ^ (2 : ℕ) =
        a k * RecoveryRateBudget.recoveryDefect q eta k + e k)
    (hrecovery : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
      0 ≤ RecoveryRateBudget.recoveryDefect q eta k ∧
        RecoveryRateBudget.recoveryDefect q eta k ≤ w) :
    Irrational x := by
  have hbudget := cofinal_log_budget_of_normalized_recovery
    Lsmall q eta a e w hw hwlt hmult herror hreadout hrecovery
  obtain ⟨c, hc, hdecay⟩ :=
    CofinalLogMargin.cofinal_decay_of_exists_strict_log_margin
      f (fun k : ℕ => PolynomialLattice.realEval (P k) x)
      Lsmall ((25493 : ℝ) / 72000)
      hf hLsmall heval hanalytic hbudget
  apply PolynomialBridge.irrational_of_cofinal_quadratic_decay x c hc
  intro N
  obtain ⟨k, hk, hpos, hupper⟩ := hdecay N
  exact ⟨k, hk, P k, hdegree k, hpos, hupper⟩

/-- Construct the normalized and canonically cleared actual moment
polynomials, then apply the general recovery-rate receiver at the actual
zeta-seven value. Positivity, exact prime split, the new analytic
asymptotic, raw-cost/error providers, and cofinal recovery remain theorem
hypotheses. -/
theorem series7_irrational_of_constructed_moment_recovery
    (h : ℕ → ℕ) (W : ℕ → ℚ[X])
    (poles : (k : ℕ) → Fin (h k) → ℕ)
    (Lsmall Llarge q : ℕ → ℕ) (eta a e : ℕ → ℝ) (w : ℝ)
    (hh : ∀ k : ℕ, h k ≤ k)
    (hraw : ∀ k : ℕ,
      0 < (AffineMomentDeterminant.momentDeterminant (W k) (poles k)).eval₂
        (Rat.castHom ℝ) Zeta7Spine.SeriesIsolation.Value.value)
    (hsplit : ∀ k : ℕ,
      CanonicalNormalization.denominator
          (Zeta7Spine.SeriesIsolation.Moment.normalizedMoment (W k) (poles k)) =
        Llarge k * Lsmall k)
    (hanalytic : ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        Real.log
            ((Zeta7Spine.SeriesIsolation.Moment.normalizedMoment (W k) (poles k)).eval₂
              (Rat.castHom ℝ) Zeta7Spine.SeriesIsolation.Value.value * (Llarge k : ℝ)) ≤
          -((25493 : ℝ) / 72000 - ε) * (k : ℝ) ^ (2 : ℕ))
    (hw : 0 ≤ w) (hwlt : w < (25493 : ℝ) / 59940)
    (hmult : ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        a k ≤ (333 : ℝ) / 400 + ε)
    (herror : ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k → e k ≤ ε)
    (hreadout : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      Real.log (Lsmall k : ℝ) / (k : ℝ) ^ (2 : ℕ) =
        a k * RecoveryRateBudget.recoveryDefect q eta k + e k)
    (hrecovery : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
      0 ≤ RecoveryRateBudget.recoveryDefect q eta k ∧
        RecoveryRateBudget.recoveryDefect q eta k ≤ w) :
    Irrational Zeta7Spine.SeriesIsolation.Value.value := by
  have hproduct_ne_zero : ∀ k : ℕ, Llarge k * Lsmall k ≠ 0 := by
    intro k
    rw [← hsplit k]
    exact (CanonicalNormalization.denominator_pos
      (Zeta7Spine.SeriesIsolation.Moment.normalizedMoment (W k) (poles k))).ne'
  have hLlarge : ∀ k : ℕ, 0 < Llarge k := by
    intro k
    apply Nat.pos_of_ne_zero
    intro hz
    apply hproduct_ne_zero k
    rw [hz, zero_mul]
  have hLsmall : ∀ k : ℕ, 0 < Lsmall k := by
    intro k
    apply Nat.pos_of_ne_zero
    intro hz
    apply hproduct_ne_zero k
    rw [hz, mul_zero]
  refine irrational_of_recovery_rate
    Zeta7Spine.SeriesIsolation.Value.value
    (fun k : ℕ => Zeta7Spine.SeriesIsolation.Moment.clearedMoment (W k) (poles k))
    (fun k : ℕ =>
      (Zeta7Spine.SeriesIsolation.Moment.normalizedMoment (W k) (poles k)).eval₂
        (Rat.castHom ℝ) Zeta7Spine.SeriesIsolation.Value.value * (Llarge k : ℝ))
    Lsmall q eta a e w
    ?_ ?_ hLsmall ?_ hanalytic hw hwlt hmult herror hreadout hrecovery
  · intro k
    have hnormalized_degree :
        (Zeta7Spine.SeriesIsolation.Moment.normalizedMoment (W k) (poles k)).natDegree ≤
          h k :=
      (CanonicalNormalization.natDegree_positiveNormalize_le
        (AffineMomentDeterminant.momentDeterminant (W k) (poles k))).trans
          (AffineMomentDeterminant.momentDeterminant_natDegree_le (W k) (poles k))
    exact (CanonicalNormalization.natDegree_integerPolynomial_le
      (Zeta7Spine.SeriesIsolation.Moment.normalizedMoment (W k) (poles k))).trans
        (hnormalized_degree.trans (hh k))
  · intro k
    have hnormal_pos := CanonicalNormalization.eval₂_positiveNormalize_pos
      (AffineMomentDeterminant.momentDeterminant (W k) (poles k))
      Zeta7Spine.SeriesIsolation.Value.value (hraw k)
    have hlarge_real : (0 : ℝ) < (Llarge k : ℝ) := Nat.cast_pos.mpr (hLlarge k)
    exact mul_pos hnormal_pos hlarge_real
  · intro k
    change (CanonicalNormalization.integerPolynomial
      (Zeta7Spine.SeriesIsolation.Moment.normalizedMoment (W k) (poles k))).eval₂
        (Int.castRingHom ℝ) Zeta7Spine.SeriesIsolation.Value.value =
      ((Zeta7Spine.SeriesIsolation.Moment.normalizedMoment (W k) (poles k)).eval₂
        (Rat.castHom ℝ) Zeta7Spine.SeriesIsolation.Value.value * (Llarge k : ℝ)) *
          (Lsmall k : ℝ)
    rw [CanonicalNormalization.eval₂_integerPolynomial, hsplit k, Nat.cast_mul]
    ring

end Zeta7Spine.SeriesIsolation.Recovery
