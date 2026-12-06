import Frontdoor.Definitions

/-!
# Admitted integer systems for the general witnessed-frontier input

These are definitions and receiving interfaces for the existing B-Tier
`GENERAL_WITNESSED_FRONTIER`, Sections 1--3 of
`NUMBER_FRONTIER_General_Theorem.md`.

The paper indexes variable digits and weights from one. Here `c n` and
`w n` represent its `c_(n+1)` and `w_(n+1)`. The denominator `q n` and
prefix numerator retain their paper index: the prefix at `n` contains
exactly `n` variable digits.

No concrete FRONTDOOR base, clipped alphabet, dimension interpolation, or
critical-measure conclusion is assumed in these generic definitions.
Static source candidate; no native compilation is asserted.
-/

noncomputable section

open scoped BigOperators

namespace NumberTheory.Frontdoor.General

/-- Integer input data, independent of FRONTDOOR's cubic specialization. -/
structure System where
  p0 : ℤ
  q : ℕ → ℕ
  r : ℕ → ℕ
  w : ℕ → ℕ

/-- Exact admission conditions of the general B-Tier theorem.

Positivity of every denominator is a convenient redundant form of the
paper's positive initial denominator and positive-ratio recurrence.
Weights are nondecreasing and tend to infinity; neither condition may be
dropped when this interface is used as an axiom.
-/
structure Admitted (S : System) : Prop where
  q_positive : ∀ n : ℕ, 0 < S.q n
  step : ∀ n : ℕ, S.q (n + 1) = S.r n * S.q n
  weights_ge_four : ∀ n : ℕ, 4 ≤ S.w n
  weights_mono : Monotone S.w
  weights_unbounded : ∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K ≤ S.w n
  ratio_admits : ∀ n : ℕ, 2 * S.w n ≤ S.r n

def alphabet (S : System) (n : ℕ) : ℕ :=
  S.r n / S.w n

def Admissible (S : System) (c : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ c n ∧ c n ≤ alphabet S n

def value (S : System) (c : ℕ → ℕ) : ℝ :=
  (S.p0 : ℝ) / (S.q 0 : ℝ) +
    ∑' n : ℕ, (c n : ℝ) / (S.q (n + 1) : ℝ)

/-- The seed plus the first `n` variable digits, cleared by `S.q n`. -/
def prefixNum (S : System) (c : ℕ → ℕ) : ℕ → ℤ
  | 0 => S.p0
  | n + 1 => (S.r n : ℤ) * prefixNum S c n + (c n : ℤ)

def H (S : System) : Set ℝ :=
  value S '' {c : ℕ → ℕ | Admissible S c}

def prefixCount (S : System) (n : ℕ) : ℕ :=
  ∏ j ∈ Finset.range n, alphabet S j

/-- Explicit cover width, not an asserted exact cylinder diameter. -/
def coverWidth (S : System) (n : ℕ) : ℝ :=
  2 / ((S.w n : ℝ) * (S.q n : ℝ))

/-- The quantitative balance needed for finite positive critical measure.
Constants are allowed to depend on both the integer system and the exponent.
-/
def CriticalBalance (S : System) (d : ℝ) : Prop :=
  ∃ c C : ℝ, ∃ n₀ : ℕ,
    0 < c ∧ 0 < C ∧ ∀ n : ℕ, n₀ ≤ n →
      c ≤ (prefixCount S n : ℝ) * coverWidth S n ^ d ∧
      (prefixCount S n : ℝ) * coverWidth S n ^ d ≤ C

/-- Selected arithmetic and topology consequences of the general theorem.

These are conclusions supplied only after `Admitted S` has been established.
This record contains no dimension or finite-positive-critical-measure field.
-/
structure CoreConclusion (S : System) : Prop where
  summable : ∀ c : ℕ → ℕ, Admissible S c →
    Summable (fun n : ℕ => (c n : ℝ) / (S.q (n + 1) : ℝ))
  prefix_identity : ∀ c : ℕ → ℕ, ∀ n : ℕ,
    (prefixNum S c n : ℝ) / (S.q n : ℝ) =
      (S.p0 : ℝ) / (S.q 0 : ℝ) +
        ∑ j ∈ Finset.range n, (c j : ℝ) / (S.q (j + 1) : ℝ)
  residual : ∀ c : ℕ → ℕ, Admissible S c → ∀ n : ℕ,
    0 < (S.q n : ℝ) * value S c - (prefixNum S c n : ℝ) ∧
      (S.q n : ℝ) * value S c - (prefixNum S c n : ℝ) ≤
        2 / (S.w n : ℝ)
  irrational : ∀ c : ℕ → ℕ, Admissible S c → Irrational (value S c)
  continuous : ContinuousOn (value S) {c : ℕ → ℕ | Admissible S c}
  injective : Set.InjOn (value S) {c : ℕ → ℕ | Admissible S c}
  compact : IsCompact (H S)
  perfect : Perfect (H S)
  continuum : Cardinal.mk {x : ℝ // x ∈ H S} = Cardinal.continuum

end NumberTheory.Frontdoor.General
