import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE_uncompiled
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! WX06 supplication_03: literal digit grids, block readout, and the
remaining local polynomial-construction contract. The contract is a Prop,
not an axiom or a claim that the polynomial has already been constructed.
Prepared source; native verification pending. -/

noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace NumberTheory.FrontdoorSpecialisation1
open NumberTheory.Frontdoor

def wx06DigitGrid (b : ℕ) (s : ℝ) (j : ℕ) : Finset ℝ := by
  classical
  exact (Finset.range (alphabet b s j)).image
    (fun r : ℕ => ((r : ℝ) + 1) / (denom b (j+1) : ℝ))

theorem wx06DigitGrid_card (b : ℕ) (s : ℝ) (j : ℕ) :
    (wx06DigitGrid b s j).card = alphabet b s j := by
  classical
  have hinj : Function.Injective
      (fun r : ℕ => ((r : ℝ) + 1) / (denom b (j+1) : ℝ)) := by
    intro r t h
    have hq : (denom b (j+1) : ℝ) ≠ 0 := ne_of_gt (denom_cast_positive b (j+1))
    have h' : (r : ℝ) + 1 = (t : ℝ) + 1 := by
      exact (div_left_inj' hq).1 h
    have hrt : (r : ℝ) = (t : ℝ) := by linarith
    exact_mod_cast hrt
  unfold wx06DigitGrid
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- Overwriting all selected positions makes the block map independent
of their old values. This is the exact invariance needed by the product step. -/
theorem wx06_replaceBlock_congr {d : ℕ} {a a' : ℕ → ℝ}
    (J : Fin d → ℕ) (u : Fin d → ℝ)
    (h : ∀ j, (¬ ∃ i : Fin d, J i = j) → a j = a' j) :
    replaceBlock a J u = replaceBlock a' J u := by
  classical
  funext j
  unfold replaceBlock
  split_ifs with hj
  · rfl
  · exact h j hj

def wx06BlockEval (P : PrimeFamily) (ν : PrimeIndex P → Measure ℝ)
    (b : ℕ) (s : ℝ) (c : DigitCode b s) (T : ScalarTest P)
    (J : Fin T.1 → ℕ) (u : Fin T.1 → ℝ) : ℂ :=
  evalQPoly T.2.2.2.1
    (fun i => response (ν (T.2.1.1 i))
      (replaceBlock (digitCoefficients b s c) J u) (T.2.2.1.1 : ℂ))

def wx06BadGrid (P : PrimeFamily) (ν : PrimeIndex P → Measure ℝ)
    (b : ℕ) (s : ℝ) (c : DigitCode b s) (T : ScalarTest P)
    (J : Fin T.1 → ℕ) : Finset (Fin T.1 → ℝ) := by
  classical
  exact (Fintype.piFinset (fun i => wx06DigitGrid b s (J i))).filter
    (fun u => wx06BlockEval P ν b s c T J u = 0)

def wx06ConditionalBadFraction (P : PrimeFamily) (ν : PrimeIndex P → Measure ℝ)
    (b : ℕ) (s : ℝ) (c : DigitCode b s) (T : ScalarTest P)
    (J : Fin T.1 → ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((wx06BadGrid P ν b s c T J).card /
    (∏ i : Fin T.1, (alphabet b s (J i) : ℝ)))

/-- Local algebraic obligation: construct a nonzero polynomial for almost
every complement, on the actual finite grid. No probability bound or
scalar-nullity conclusion is included. Discharge by affine numerator and
denominator, exact covariance Jacobian, local dominance and clearing. -/
def WX06BlockPolynomial (P : PrimeFamily) (ν : PrimeIndex P → Measure ℝ) : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (s : ℝ), 0 < s → s < 1 →
    ∀ (T : ScalarTest P) (n : ℕ) (J : Fin T.1 → ℕ),
      RankBlock P ν b hb s T.2.1.1 T.2.2.1.1 n J →
      ∀ᵐ c ∂(codeLaw b hb s),
        ∃ R : MvPolynomial (Fin T.1) ℝ, R ≠ 0 ∧
          R.totalDegree ≤ T.1 * polyDegree T.2.2.2.1 ∧
          ∀ u ∈ Fintype.piFinset (fun i => wx06DigitGrid b s (J i)),
            (wx06BlockEval P ν b s c T J u = 0 ↔ MvPolynomial.eval u R = 0)

end NumberTheory.FrontdoorSpecialisation1
