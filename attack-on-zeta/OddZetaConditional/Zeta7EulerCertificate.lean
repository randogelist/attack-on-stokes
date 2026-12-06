import OddZetaConditional
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Zeta(7) exact Euler-enclosure certificate

The certificate is independent of the determinant, PhaseData, RH, Mellin,
Jensen and prime-sum providers. Integer arithmetic constructs the endpoints
of an Euler-transformed eta-series enclosure and tests that the entire
factorial-scaled interval is separated from the integer lattice.

The paper derivation of the enclosure is in calibration/ZETA7_EULER_CERTIFICATE.md.
The theorem EulerEnclosure remains an explicit analytic theorem-provider
argument until that derivation is formalized. Cofinal success is OPEN.
The finite example is an exact check, not an infinite witness.
PREPARED_SOURCE: no native work pass, no new custom axiom or sorry.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta7EulerCertificate

/-- A common denominator; using J! avoids a separate lcm implementation. -/
def eulerQ (J : ℕ) : ℕ := J.factorial ^ 7

def eulerDen (J : ℕ) : ℕ := 63 * 2 ^ J * eulerQ J

def eulerWidth (J : ℕ) : ℕ := 64 * eulerQ J

/-- Integer numerator of the j-th finite difference after multiplication
by (J!)^7, for j<J. Each r+1 divides J!. -/
def differenceNumerator (J j : ℕ) : ℤ :=
  (Finset.range (j + 1)).sum (fun r =>
    (-1 : ℤ) ^ r * (Nat.choose j r : ℤ) *
      ((J.factorial / (r + 1) : ℕ) : ℤ) ^ 7)

def eulerNum (J : ℕ) : ℤ :=
  64 * (Finset.range J).sum (fun j =>
    (2 : ℤ) ^ (J - (j + 1)) * differenceNumerator J j)

/-- Reciprocal of the separation margin at square index k*k. -/
def eulerScale (k : ℕ) : ℕ := 2 ^ (k * k)

theorem eulerDen_pos (J : ℕ) : 0 < eulerDen J := by
  unfold eulerDen eulerQ
  positivity

theorem eulerScale_pos (k : ℕ) : 0 < eulerScale k := by
  unfold eulerScale
  positivity

/-- The entire interval k!*[A/D,(A+W)/D] must lie between
b+1/B and b+1-1/B, where B=2^(k*k). Cross multiplication
makes this an exact integer check without real evaluation. -/
def EulerCellConditions (k J : ℕ) (b : ℤ) : Prop :=
  b * (eulerDen J : ℤ) * (eulerScale k : ℤ) + (eulerDen J : ℤ) ≤
    (k.factorial : ℤ) * eulerNum J * (eulerScale k : ℤ) ∧
  (k.factorial : ℤ) * (eulerNum J + (eulerWidth J : ℤ)) *
      (eulerScale k : ℤ) + (eulerDen J : ℤ) ≤
    (b + 1) * (eulerDen J : ℤ) * (eulerScale k : ℤ)

instance (k J : ℕ) (b : ℤ) : Decidable (EulerCellConditions k J b) := by
  unfold EulerCellConditions
  infer_instance

def eulerCellCheck (k J : ℕ) (b : ℤ) : Bool :=
  decide (EulerCellConditions k J b)

/-- The only possible cell for a passing enclosure is given by the
Euclidean quotient of its lower endpoint. -/
def eulerCell (k J : ℕ) : ℤ :=
  ((k.factorial : ℤ) * eulerNum J) / (eulerDen J : ℤ)

def eulerCheck (k J : ℕ) : Bool :=
  eulerCellCheck k J (eulerCell k J)

theorem eulerCellCheck_iff (k J : ℕ) (b : ℤ) :
    eulerCellCheck k J b = true ↔ EulerCellConditions k J b := by
  simp [eulerCellCheck]

/-- Concrete arithmetic examples on the actual Euler-series numerators.
These are finite examples only, not a proof of cofinal success. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem eulerCheck_k3_j12 : eulerCheck 3 12 = true := by decide

theorem eulerCheck_zeroTerms : eulerCheck 3 0 = false := by decide

noncomputable section

/-- Exact enclosure of the actual Mathlib zeta value.
This statement has the paper proof recorded separately; it is not
declared as an axiom and is not proved in this Lean receiver. -/
def EulerEnclosure : Prop :=
  ∀ J : ℕ,
    (eulerNum J : ℝ) / (eulerDen J : ℝ) ≤ oddZeta 3 ∧
    oddZeta 3 ≤ ((eulerNum J : ℝ) + (eulerWidth J : ℝ)) /
      (eulerDen J : ℝ)

/-- General finite soundness, for any real value inside the certified
rational interval. This does not depend on a conjectural property of zeta. -/
theorem eulerCell_sound (x : ℝ) (k J : ℕ) (b : ℤ)
    (hxL : (eulerNum J : ℝ) / (eulerDen J : ℝ) ≤ x)
    (hxU : x ≤ ((eulerNum J : ℝ) + (eulerWidth J : ℝ)) /
      (eulerDen J : ℝ))
    (H : eulerCellCheck k J b = true) :
    ∀ z : ℤ, 1 / (eulerScale k : ℝ) ≤
      |(k.factorial : ℝ) * x - (z : ℝ)| := by
  have H' := (eulerCellCheck_iff k J b).mp H
  let D : ℝ := eulerDen J
  let B : ℝ := eulerScale k
  let A : ℝ := eulerNum J
  let W : ℝ := eulerWidth J
  let F : ℝ := k.factorial
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast eulerDen_pos J
  have hB : 0 < B := by
    dsimp [B]
    exact_mod_cast eulerScale_pos k
  have hF : 0 < F := by
    dsimp [F]
    exact_mod_cast Nat.factorial_pos k
  have hL : (b : ℝ) * D * B + D ≤ F * A * B := by
    dsimp only [D, B, F, A]
    exact_mod_cast H'.1
  have hU : F * (A + W) * B + D ≤ ((b : ℝ) + 1) * D * B := by
    dsimp only [D, B, F, A, W]
    exact_mod_cast H'.2
  have hlow : (b : ℝ) + 1 / B ≤ F * A / D := by
    calc
      _ = ((b : ℝ) * B + 1) / B := by
        field_simp [hB.ne'] <;> ring
      _ ≤ _ := (div_le_div_iff₀ hB hD).2 (by nlinarith only [hL])
  have hupp : F * (A + W) / D ≤ (b : ℝ) + 1 - 1 / B := by
    calc
      _ ≤ (((b : ℝ) + 1) * B - 1) / B :=
        (div_le_div_iff₀ hD hB).2 (by nlinarith only [hU])
      _ = _ := by field_simp [hB.ne'] <;> ring
  change A / D ≤ x at hxL
  change x ≤ (A + W) / D at hxU
  have hLX := mul_le_mul_of_nonneg_left hxL hF.le
  have hUX := mul_le_mul_of_nonneg_left hxU hF.le
  rw [← mul_div_assoc] at hLX hUX
  have hl := hlow.trans hLX
  have hu := hUX.trans hupp
  intro z
  change 1 / B ≤ |F * x - (z : ℝ)|
  by_cases hz : z ≤ b
  · have hzR : (z : ℝ) ≤ (b : ℝ) := by exact_mod_cast hz
    have hh : 1 / B ≤ F * x - (z : ℝ) := by linarith only [hl, hzR]
    exact hh.trans (le_abs_self _)
  · have hz' : b + 1 ≤ z := by omega
    have hzR : (b : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hz'
    have hh : 1 / B ≤ -(F * x - (z : ℝ)) := by linarith only [hu, hzR]
    exact hh.trans (neg_le_abs _)

theorem eulerCheck_sound (E : EulerEnclosure) (k J : ℕ)
    (H : eulerCheck k J = true) :
    ∀ z : ℤ, 1 / (eulerScale k : ℝ) ≤
      |(k.factorial : ℝ) * oddZeta 3 - (z : ℝ)| :=
  eulerCell_sound (oddZeta 3) k J (eulerCell k J) (E J).1 (E J).2 H

/-- Elementary denominator clearing, independent of PhaseData. -/
theorem rational_factorial_clears (q : ℚ) (k : ℕ) (hk : q.den ≤ k) :
    ∃ z : ℤ, (k.factorial : ℝ) * (q : ℝ) = (z : ℝ) := by
  obtain ⟨d, hd⟩ := Nat.dvd_factorial q.den_pos hk
  have hdR : (k.factorial : ℝ) = (q.den : ℝ) * (d : ℝ) := by
    exact_mod_cast hd
  have hp : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  refine ⟨q.num * (d : ℤ), ?_⟩
  rw [Rat.cast_def, hdR]
  push_cast
  field_simp [hp.ne'] <;> ring

/-- OPEN arithmetic certificate: a successful exact check at arbitrarily
large factorial indices. There is no requirement to compute a determinant
or a prime modulus. Finite tests alone cannot establish this proposition. -/
def CofinalEulerCertificate : Prop :=
  ∀ N : ℕ, ∃ (k J : ℕ), N ≤ k ∧ eulerCheck k J = true

/-- Independent receiving theorem. No PhaseData or previous soft axiom
is used. The classical enclosure and cofinal integer certificate are
explicit theorem arguments. -/
theorem ZETA7_IRRATIONAL_OF_COFINAL_EULER_CERTIFICATE
    (E : EulerEnclosure) (G : CofinalEulerCertificate) :
    Irrational (oddZeta 3) := by
  classical
  by_contra hn
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hn
  obtain ⟨k, J, hk, hcheck⟩ := G q.den
  obtain ⟨z, hz⟩ := rational_factorial_clears q k hk
  have H := eulerCheck_sound E k J hcheck z
  rw [hq, hz, sub_self, abs_zero] at H
  have hp : 0 < (eulerScale k : ℝ) := by
    exact_mod_cast eulerScale_pos k
  exact (not_le_of_gt (one_div_pos.mpr hp)) H

end
end AttackOnZeta.Zeta7EulerCertificate
