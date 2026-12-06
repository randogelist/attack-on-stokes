import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Irrationality operator: exact integer-form certificate

Prepared source only. The analytic tail provider for the full lacunary
family is explicit, not admitted as an axiom or a completed theorem.
-/

namespace IrrationalityOperator

/-- Arbitrarily small strictly positive integer linear forms in x. -/
def PositiveCertificate (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ p q : ℤ, 0 < (q : ℝ) * x - (p : ℝ) ∧
      (q : ℝ) * x - (p : ℝ) < ε

theorem irrational_of_positiveCertificate {x : ℝ}
    (hforms : PositiveCertificate x) : Irrational x := by
  rw [irrational_iff_ne_rational]
  intro a b hb hx
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hb2 : 0 < (b : ℝ)^2 := sq_pos_of_ne_zero hbR
  obtain ⟨p, q, hpos, hsmall⟩ :=
    hforms (1 / (b : ℝ)^2) (one_div_pos.mpr hb2)
  have heq : (b : ℝ) * x = (a : ℝ) := by
    rw [hx]
    field_simp [hbR] <;> ring
  have hcast : ((b * (q * a - p * b) : ℤ) : ℝ) =
      (b : ℝ)^2 * ((q : ℝ) * x - (p : ℝ)) := by
    push_cast
    calc
      _ = (b : ℝ) * ((q : ℝ) * ((b : ℝ) * x) -
          (p : ℝ) * (b : ℝ)) := by rw [heq]
      _ = _ := by ring
  have hposR : 0 < ((b * (q * a - p * b) : ℤ) : ℝ) := by
    rw [hcast]
    exact mul_pos hb2 hpos
  have hltR : ((b * (q * a - p * b) : ℤ) : ℝ) < 1 := by
    rw [hcast, mul_comm]
    exact (lt_div_iff₀ hb2).mp hsmall
  have hpZ : 0 < b * (q * a - p * b) := by exact_mod_cast hposR
  have hlZ : b * (q * a - p * b) < 1 := by exact_mod_cast hltR
  omega

/-- Denominator product of the first n rational summands. -/
def denominator (B : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => denominator B n * B n

/-- Numerator corresponding to the unreduced denominator product. -/
def numerator (A B : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => numerator A B n * B n + A n * denominator B n

/-- The first n rational summands, evaluated in the real numbers. -/
noncomputable def partial (A B : ℕ → ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => partial A B n + (A n : ℝ) / (B n : ℝ)

theorem denominator_pos (B : ℕ → ℕ) (hB : ∀ n, 0 < B n)
    (n : ℕ) : 0 < denominator B n := by
  induction n with
  | zero => simp [denominator]
  | succ n ih =>
    exact Nat.mul_pos ih (hB n)

theorem exact_denominator_clearing (A B : ℕ → ℕ)
    (hB : ∀ n, 0 < B n) (n : ℕ) :
    (denominator B n : ℝ) * partial A B n = (numerator A B n : ℝ) := by
  induction n with
  | zero => simp [denominator, numerator, partial]
  | succ n ih =>
    have hn : (B n : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (hB n))
    simp only [denominator, numerator, partial, Nat.cast_mul, Nat.cast_add]
    calc
      _ = (B n : ℝ) * ((denominator B n : ℝ) * partial A B n) +
          (A n : ℝ) * (denominator B n : ℝ) := by
            field_simp [hn] <;> ring
      _ = _ := by rw [ih]; ring

/-- General family certificate: arithmetic clearing is proved above;
the positive small-tail bound is the only external analytic input. -/
theorem irrational_of_cleared_tail (A B : ℕ → ℕ) (x : ℝ)
    (hB : ∀ n, 0 < B n)
    (hTail : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ,
      0 < x - partial A B n ∧
      (denominator B n : ℝ) * (x - partial A B n) < ε) :
    Irrational x := by
  apply irrational_of_positiveCertificate
  intro ε hε
  obtain ⟨n, hpos, hsmall⟩ := hTail ε hε
  refine ⟨(numerator A B n : ℤ), (denominator B n : ℤ), ?_⟩
  have hden : 0 < (denominator B n : ℝ) := by
    exact_mod_cast (denominator_pos B hB n)
  have heq : (((denominator B n : ℤ) : ℝ) * x -
      ((numerator A B n : ℤ) : ℝ)) =
      (denominator B n : ℝ) * (x - partial A B n) := by
    push_cast
    rw [mul_sub, exact_denominator_clearing A B hB n]
  rw [heq]
  exact ⟨mul_pos hden hpos, hsmall⟩

def lacunaryNumerator (e : ℕ) (w : ℕ → ℕ) (j : ℕ) : ℕ :=
  e * w j

def lacunaryDenominator (b d c e j : ℕ) : ℕ :=
  e * b^(d^j) + c

/-- Actual spectral trace series with rational parameter z = c/e. -/
noncomputable def hvrValue (b d c e : ℕ) (w : ℕ → ℕ) : ℝ :=
  ∑' j : ℕ, (lacunaryNumerator e w j : ℝ) /
    (lacunaryDenominator b d c e j : ℝ)

/-- First formal bridge for the explicit lacunary family. The on-paper
subexponential multiplicity bound implies hTail; that implication is a
separate formalization target. No arbitrary-series irrationality claimed. -/
theorem HVR_LACUNARY_FAMILY_IRRATIONALITY_of_tail
    (b d c e : ℕ) (w : ℕ → ℕ)
    (hb : 0 < b) (he : 0 < e)
    (hTail : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ,
      0 < hvrValue b d c e w -
        partial (lacunaryNumerator e w) (lacunaryDenominator b d c e) n ∧
      (denominator (lacunaryDenominator b d c e) n : ℝ) *
        (hvrValue b d c e w -
          partial (lacunaryNumerator e w) (lacunaryDenominator b d c e) n) < ε) :
    Irrational (hvrValue b d c e w) := by
  apply irrational_of_cleared_tail (lacunaryNumerator e w)
    (lacunaryDenominator b d c e) (hvrValue b d c e w)
  · intro j
    unfold lacunaryDenominator
    have hp : 0 < b^(d^j) := by positivity
    have hm : 0 < e * b^(d^j) := Nat.mul_pos he hp
    omega
  · exact hTail

end IrrationalityOperator
