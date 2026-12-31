import CollatzDeltaOne.Spine.Statement

/-! The two hypotheses, the ordinary map, and the finite arithmetic tests.
All times count ordinary C steps. All progression indices start at zero. -/

namespace CollatzDeltaOne.Monks

set_option autoImplicit false

abbrev CX_pos : Prop := CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY

def apTerm (i : ℕ) : ℕ := 3 * i + 2

/-- A start is credited once if a time in the inclusive interval [0,T] works. -/
def hitBy (T n : ℕ) : Prop :=
  0 < ((Finset.range (T + 1)).filter fun t =>
    CollatzDensity.ordinaryOrbit t n = 1).card

instance (T n : ℕ) : Decidable (hitBy T n) := by
  unfold hitBy
  infer_instance

/-- Indices i < N whose progression terms have a finite witness by T. -/
def indices (N T : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun i => hitBy T (apTerm i)

/-- Count each left index just once, regardless of how many multipliers work. -/
def starts (S : Finset ℕ) (J h : ℕ) : Finset ℕ :=
  S.filter fun i =>
    0 < ((Finset.range J).filter fun r => i + (r + 1) * h ∈ S).card

/-- Exceptional positive steps h prime to 3 with at least N/J left indices.
The output deadline R tests the ordinary orbit starting from h itself. -/
def exceptions (J N T R : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun h =>
    0 < h ∧ h % 3 ≠ 0 ∧ J * h ≤ N ∧
    N ≤ J * (starts (indices N T) J h).card ∧ ¬ hitBy R h

/-- The sole arithmetic hypothesis. At a cofinal set of scales, the
number of exceptional steps is small compared with the fourth root of N.
The scale is chosen before the input deadline. -/
def CX_arith : Prop :=
  ∀ J : ℕ, 0 < J → ∀ k : ℕ, 0 < k → ∀ m₀ : ℕ, ∃ m : ℕ, m₀ ≤ m ∧
    ∀ T : ℕ, ∃ R : ℕ, T ≤ R ∧
      k * (exceptions J (16 ^ m) T R).card < 2 ^ m

def Progression : Prop :=
  ∀ i : ℕ, CollatzDensity.OrdinaryTerminates (apTerm i)

def Statement : Prop :=
  CX_pos → CX_arith → CollatzDensity.OrdinaryCollatz

end CollatzDeltaOne.Monks
