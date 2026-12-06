import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Shared interfaces only. No edge theorem or bridge is imported here. -/
namespace IrrationalityOperator.Intermediate

def SmallIntegerForms (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ p q : ℤ, 0 < (q : ℝ) * x - (p : ℝ) ∧
      (q : ℝ) * x - (p : ℝ) < ε

def denominator (B : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => denominator B n * B n

def numerator (A B : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => numerator A B n * B n + A n * denominator B n

noncomputable def seriesTerm (A B : ℕ → ℕ) (j : ℕ) : ℝ :=
  (A j : ℝ) / (B j : ℝ)

noncomputable def partialSum (A B : ℕ → ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => partialSum A B n + seriesTerm A B n

noncomputable def seriesValue (A B : ℕ → ℕ) : ℝ :=
  ∑' j : ℕ, seriesTerm A B j

def CofinalSupport (A : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∃ j : ℕ, n ≤ j ∧ 0 < A j

def EventuallyZero (A : ℕ → ℕ) : Prop :=
  ∃ n : ℕ, ∀ j : ℕ, n ≤ j → A j = 0

def PositiveTail (A B : ℕ → ℕ) (x : ℝ) : Prop :=
  ∀ n : ℕ, 0 < x - partialSum A B n

def ExactPrefix (A B : ℕ → ℕ) (x : ℝ) : Prop :=
  ∃ n : ℕ, x = partialSum A B n

def TailAdmission (A B : ℕ → ℕ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ,
    0 < x - partialSum A B n ∧
    (denominator B n : ℝ) * (x - partialSum A B n) < ε

/-- Only the analytic inequalities remain external. -/
structure EnvelopeInputs (A B : ℕ → ℕ) (x : ℝ)
    (U V : ℕ → ℝ) : Prop where
  denominator_bound : ∀ n, (denominator B n : ℝ) ≤ U n
  tail_bound : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → x - partialSum A B n ≤ V n
  small_product : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → U n * V n < ε

end IrrationalityOperator.Intermediate
