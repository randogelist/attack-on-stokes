import FRONTDOOR_SPECIALISATION_1.WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE.supplication_03.BlockPolynomial_uncompiled
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Tactic.NormNum

/-! WX06 supplication_04: the sharp Schwartz–Zippel estimate on dependent
finite grids. The nonzero polynomial is an ordinary theorem argument.
Prepared proof bodies; native verification pending. -/

noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace NumberTheory.FrontdoorSpecialisation1
open NumberTheory.Frontdoor

theorem wx06_sz_fraction_le {d : ℕ} (R : MvPolynomial (Fin d) ℝ)
    (hR : R ≠ 0) (S : Fin d → Finset ℝ) (D m : ℕ)
    (hD : R.totalDegree ≤ D) (hm : 0 < m) (hS : ∀ i, m ≤ (S i).card) :
    ENNReal.ofReal (((Fintype.piFinset S).filter
      (fun u => MvPolynomial.eval u R = 0)).card /
        (∏ i, ((S i).card : ℝ))) ≤ ENNReal.ofReal ((D : ℝ) / (m : ℝ)) := by
  classical
  have hsz : (((Fintype.piFinset S).filter
      (fun u => MvPolynomial.eval u R = 0)).card : ℚ≥0) /
        (∏ i, ((S i).card : ℚ≥0)) ≤ (D : ℚ≥0) / (m : ℚ≥0) := by
    refine (MvPolynomial.schwartz_zippel_sup_sum hR S).trans ?_
    apply Finset.sup_le
    intro a ha
    calc
      (∑ i : Fin d, (a i : ℚ≥0) / ((S i).card : ℚ≥0))
          ≤ ∑ i : Fin d, (a i : ℚ≥0) / (m : ℚ≥0) := by
            apply Finset.sum_le_sum
            intro i _
            exact div_le_div_of_nonneg_left (zero_le _) (by exact_mod_cast hm)
              (by exact_mod_cast hS i)
      _ = (∑ i : Fin d, (a i : ℚ≥0)) / (m : ℚ≥0) := by
            rw [Finset.sum_div]
      _ ≤ (D : ℚ≥0) / (m : ℚ≥0) := by
            apply div_le_div_of_nonneg_right _ (zero_le _)
            have hdeg : (∑ i : Fin d, a i) ≤ D := by
              simpa only [Finsupp.sum_fintype] using
                (MvPolynomial.le_totalDegree ha).trans hD
            exact_mod_cast hdeg
  apply ENNReal.ofReal_le_ofReal
  exact_mod_cast hsz

/-- Translate the finite-grid bound to the exact WX06 bad fraction. -/
theorem wx06_conditional_fraction_le (P : PrimeFamily) (ν : PrimeIndex P → Measure ℝ)
    (b : ℕ) (s : ℝ) (c : DigitCode b s) (T : ScalarTest P)
    (J : Fin T.1 → ℕ) (m : ℕ) (hm : 0 < m)
    (hM : ∀ i, m ≤ alphabet b s (J i))
    (R : MvPolynomial (Fin T.1) ℝ) (hR : R ≠ 0)
    (hD : R.totalDegree ≤ T.1 * polyDegree T.2.2.2.1)
    (hread : ∀ u ∈ Fintype.piFinset (fun i => wx06DigitGrid b s (J i)),
      (wx06BlockEval P ν b s c T J u = 0 ↔ MvPolynomial.eval u R = 0)) :
    wx06ConditionalBadFraction P ν b s c T J ≤ gridBound P T m := by
  classical
  let S : Fin T.1 → Finset ℝ := fun i => wx06DigitGrid b s (J i)
  have hfilter : wx06BadGrid P ν b s c T J =
      (Fintype.piFinset S).filter (fun u => MvPolynomial.eval u R = 0) := by
    ext u
    simp only [wx06BadGrid, S, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨h.1, (hread u h.1).1 h.2⟩
    · intro h
      exact ⟨h.1, (hread u h.1).2 h.2⟩
  have hcard : ∀ i, m ≤ (S i).card := by
    intro i
    simpa [S, wx06DigitGrid_card] using hM i
  have hbound := wx06_sz_fraction_le R hR S
    (T.1 * polyDegree T.2.2.2.1) m hD hm hcard
  unfold wx06ConditionalBadFraction
  rw [hfilter]
  simpa only [S, wx06DigitGrid_card, gridBound, Nat.cast_mul] using hbound

end NumberTheory.FrontdoorSpecialisation1
