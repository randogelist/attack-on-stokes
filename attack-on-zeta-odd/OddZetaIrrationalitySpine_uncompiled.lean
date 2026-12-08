import OddZetaSOLOBOLOAX_uncompiled
import PearsonWindowArithmetic_uncompiled
import Mathlib.NumberTheory.Real.Irrational

/-!
# TRANS_34 / TRANS_35 — conditional odd-zeta irrationality spine [UNCOMPILED]

This is the formula-level conditional assembly.

The sole SOLOBOLO AX is a proposition-valued argument. Pearson source data are
not hidden axioms: they are explicit matrix-pencil providers carrying the
rank, arithmetic normalization, and analytic decay obligations.

The finite theorem proves at least one irrational coordinate in a certified
window. The cofinal theorem assumes such a certificate for every starting
window and derives infinitely many irrational odd zeta values.
-/

noncomputable section
namespace ZetaOdd.Irrationality

open ZetaOdd.SOLOBOLO
open ZetaOdd.Pearson

/-- The actual odd-zeta sequence, indexed by weights 3,5,7,... . -/
def oddZetaSequence (k : ℕ) : ℝ :=
  oddZetaValue k

/-- A finite length-K window beginning at index N. -/
def oddZetaWindow (K N : ℕ) : Fin K → ℝ :=
  fun i => oddZetaSequence (N + i.val)

/-- Finite-window SOLOBOLO/Pearson conditional closure. -/
theorem finite_window_conditional_closure
    {K N : ℕ} (AX : AX_SOLOBOLO_ODD_ZETA_EQUIVALENCE)
    (P : PearsonWindowProvider K (oddZetaWindow K N)) :
    (∃ i : Fin K, ∀ q : ℚ, oddZetaWindow K N i ≠ (q : ℝ)) ∧
    (∀ k n (c : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        c i * c j * oddZetaMoment k (i.val + j.val)) := by
  constructor
  · exact exists_irrational_coordinate P
  · intro k n c
    exact pearson_gram_quadratic_nonnegative (Classical.choice (AX k)) n c

/-- A cofinal family of nonempty finite Pearson windows. -/
structure CofinalPearsonWindowFamily where
  windowLength : ℕ → ℕ
  window_length_pos : ∀ N, 0 < windowLength N
  at_start : ∀ N : ℕ,
    PearsonWindowProvider (windowLength N) (oddZetaWindow (windowLength N) N)

/-- Every tail contains an irrational odd-zeta value. -/
theorem cofinal_odd_zeta_irrationality
    (AX : AX_SOLOBOLO_ODD_ZETA_EQUIVALENCE)
    (P : CofinalPearsonWindowFamily) :
    ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
      ∀ q : ℚ, oddZetaSequence k ≠ (q : ℝ) := by
  intro N
  obtain ⟨i, hi⟩ := exists_irrational_coordinate (P.at_start N)
  refine ⟨N + i.val, Nat.le_add_right N i.val, ?_⟩
  simpa [oddZetaWindow, oddZetaSequence] using hi

/-- The odd-zeta index set is unbounded, hence contains infinitely many indices. -/
theorem irrational_odd_zeta_indices_unbounded
    (AX : AX_SOLOBOLO_ODD_ZETA_EQUIVALENCE)
    (P : CofinalPearsonWindowFamily) :
    ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
      Irrational (oddZetaSequence k) := by
  intro N
  obtain ⟨k, hk, hI⟩ := cofinal_odd_zeta_irrationality AX P N
  refine ⟨k, hk, ?_⟩
  change oddZetaSequence k ∉ Set.range ((↑) : ℚ → ℝ)
  rintro ⟨q, hq⟩
  exact hI q hq.symm

/--
The conditional formula closes both levels:
(1) SOLOBOLO Pearson Gram positivity at every odd weight;
(2) cofinal irrationality under a cofinal family of explicit Pearson
    arithmetic/analytic window providers.
-/
theorem ODD_ZETA_IRRATIONALITY_CONDITIONAL_FORMULA
    (AX : AX_SOLOBOLO_ODD_ZETA_EQUIVALENCE)
    (P : CofinalPearsonWindowFamily) :
    (∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ Irrational (oddZetaSequence k)) ∧
    (∀ k n (c : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        c i * c j * oddZetaMoment k (i.val + j.val)) := by
  constructor
  · exact irrational_odd_zeta_indices_unbounded AX P
  · intro k n c
    exact pearson_gram_quadratic_nonnegative (Classical.choice (AX k)) n c

end ZetaOdd.Irrationality
