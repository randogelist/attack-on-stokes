import OddZetaConditional.Zeta7EulerCertificate

/-!
# Diagonal Euler certificates for zeta(7)

At the diagonal truncation J = k*k, the separation scale B = 2^(k*k)
is also the power of two in the Euler denominator D = 63*B*Q.
Euclidean division therefore reduces the existing exact cell check to
two bounds on the single integer residue (k!*A) mod D.

The cofinal diagonal certificate is an explicit, OPEN arithmetic
obligation. This module supplies an exact reduction and a conditional
receiver; it does not establish cofinal success or irrationality.

PREPARED_SOURCE: static source preparation only. No native work pass,
kernel audit, certification, new custom axiom, or unfinished proof term.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta7DiagonalEuler

open Zeta7EulerCertificate

/-- Euclidean remainder of the factorial-scaled lower numerator at J=k*k. -/
def diagonalResidue (k : ℕ) : ℤ :=
  ((k.factorial : ℤ) * eulerNum (k * k)) % (eulerDen (k * k) : ℤ)

/-- Algebraic cancellation of the common positive separation scale.
The split hypothesis will be supplied by Euclidean division. All
subtractions in the upper bound are integer subtractions. -/
private theorem scaled_cell_iff
    (B Q F A b R : ℤ) (hB : 0 < B)
    (hsplit : b * (63 * B * Q) + R = F * A) :
    (b * (63 * B * Q) * B + 63 * B * Q ≤ F * A * B ∧
      F * (A + 64 * Q) * B + 63 * B * Q ≤
        (b + 1) * (63 * B * Q) * B) ↔
      63 * Q ≤ R ∧ R ≤ (63 * B - 64 * F - 63) * Q := by
  have hsplitB := congrArg (fun z : ℤ => z * B) hsplit
  constructor
  · rintro ⟨hl, hu⟩
    constructor
    · by_contra hn
      have hm := mul_lt_mul_of_pos_right (lt_of_not_ge hn) hB
      nlinarith only [hl, hsplitB, hm]
    · by_contra hn
      have hm := mul_lt_mul_of_pos_right (lt_of_not_ge hn) hB
      nlinarith only [hu, hsplitB, hm]
  · rintro ⟨hl, hu⟩
    have hlow := mul_le_mul_of_nonneg_right hl hB.le
    have hupp := mul_le_mul_of_nonneg_right hu hB.le
    constructor <;> nlinarith only [hsplitB, hlow, hupp]

/-- The diagonal checker is exactly a bounded-residue condition.
This equivalence is finite integer arithmetic and has no zeta hypothesis. -/
theorem eulerCheck_diagonal_iff (k : ℕ) :
    eulerCheck k (k * k) = true ↔
      63 * (eulerQ (k * k) : ℤ) ≤ diagonalResidue k ∧
      diagonalResidue k ≤
        (63 * (eulerScale k : ℤ) - 64 * (k.factorial : ℤ) - 63) *
          (eulerQ (k * k) : ℤ) := by
  have hB : 0 < (eulerScale k : ℤ) := by
    exact_mod_cast eulerScale_pos k
  have hD : (eulerDen (k * k) : ℤ) =
      63 * (eulerScale k : ℤ) * (eulerQ (k * k) : ℤ) := by
    simp only [eulerDen, eulerScale, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hW : (eulerWidth (k * k) : ℤ) =
      64 * (eulerQ (k * k) : ℤ) := by
    simp only [eulerWidth, Nat.cast_mul, Nat.cast_ofNat]
  have hsplit :
      eulerCell k (k * k) *
          (63 * (eulerScale k : ℤ) * (eulerQ (k * k) : ℤ)) +
        diagonalResidue k = (k.factorial : ℤ) * eulerNum (k * k) := by
    rw [← hD]
    exact Int.ediv_mul_add_emod
      ((k.factorial : ℤ) * eulerNum (k * k)) (eulerDen (k * k) : ℤ)
  rw [eulerCheck, eulerCellCheck_iff]
  unfold EulerCellConditions
  rw [hD, hW]
  exact scaled_cell_iff (eulerScale k : ℤ) (eulerQ (k * k) : ℤ)
    (k.factorial : ℤ) (eulerNum (k * k)) (eulerCell k (k * k))
    (diagonalResidue k) hB hsplit

/-- The diagonal enclosure width plus one separation margin is smaller
than 1/(k+2) after factorial scaling. This is only a size estimate; it
does not assert that the Euler interval avoids an integer. -/
theorem diagonalWidthNumerator_bound (k : ℕ) (hk : 2 ≤ k) :
    (k + 2) * (64 * k.factorial + 63) < 63 * 2 ^ (k * k) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    have hsmall : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have hscale : k + 2 ≤ 2 ^ (2 * k + 1) :=
      (show k + 2 ≤ 2 ^ (k + 1) by omega).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have hstep :
        (k + 1 + 2) * (64 * (k + 1).factorial + 63) <
          (k + 2) * ((k + 2) * (64 * k.factorial + 63)) := by
      rw [Nat.factorial_succ]
      nlinarith [Nat.factorial_pos k]
    calc
      (k + 1 + 2) * (64 * (k + 1).factorial + 63)
          < (k + 2) * ((k + 2) * (64 * k.factorial + 63)) := hstep
      _ < (k + 2) * (63 * 2 ^ (k * k)) :=
        mul_lt_mul_of_pos_left ih (by omega)
      _ ≤ 2 ^ (2 * k + 1) * (63 * 2 ^ (k * k)) :=
        Nat.mul_le_mul_right _ hscale
      _ = 63 * (2 ^ (k * k) * 2 ^ (2 * k + 1)) := by ring
      _ = 63 * 2 ^ (k * k + (2 * k + 1)) := by rw [← pow_add]
      _ = 63 * 2 ^ ((k + 1) * (k + 1)) := by
        rw [show k * k + (2 * k + 1) = (k + 1) * (k + 1) by ring]

/-- OPEN: successful diagonal checks at arbitrarily large factorial
indices. The lower bound also excludes the two initial indices. -/
def DiagonalEulerCertificate : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, max N 2 ≤ k ∧ eulerCheck k (k * k) = true

/-- Expanding the checker exposes precisely the remaining integer claim. -/
theorem diagonalCertificate_iff_residues :
    DiagonalEulerCertificate ↔
      ∀ N : ℕ, ∃ k : ℕ, max N 2 ≤ k ∧
        63 * (eulerQ (k * k) : ℤ) ≤ diagonalResidue k ∧
        diagonalResidue k ≤
          (63 * (eulerScale k : ℤ) - 64 * (k.factorial : ℤ) - 63) *
            (eulerQ (k * k) : ℤ) := by
  simp only [DiagonalEulerCertificate, eulerCheck_diagonal_iff]

/-- The diagonal certificate specializes the existing cofinal certificate. -/
theorem cofinalEulerCertificate_of_diagonal
    (G : DiagonalEulerCertificate) : CofinalEulerCertificate := by
  intro N
  obtain ⟨k, hk, hcheck⟩ := G N
  exact ⟨k, k * k, le_trans (le_max_left N 2) hk, hcheck⟩

/-- Conditional receiver for the actual Mathlib zeta value. The analytic
enclosure and the open diagonal arithmetic certificate remain explicit. -/
theorem ZETA7_IRRATIONAL_OF_DIAGONAL_EULER_CERTIFICATE
    (E : EulerEnclosure) (G : DiagonalEulerCertificate) :
    Irrational (oddZeta 3) :=
  ZETA7_IRRATIONAL_OF_COFINAL_EULER_CERTIFICATE E
    (cofinalEulerCertificate_of_diagonal G)

end AttackOnZeta.Zeta7DiagonalEuler
