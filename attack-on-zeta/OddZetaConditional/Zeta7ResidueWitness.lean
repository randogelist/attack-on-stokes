import OddZetaConditional.Zeta7CarryWitness

/-!
# Exact denominator-scaled residues of rounded Euler endpoints

The remainder modulo `p * q`, not the numerator modulo `p` alone,
determines the rounded integer modulo `p`. This module proves that
identity and gives an executable nonzero-residue check for the actual
Euler endpoints. No cofinal arithmetic certificate is asserted.

Native work evidence is recorded separately for each exact source revision.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta7ResidueWitness

open Zeta7EulerCertificate Zeta7RoundedEuler

/-- Euclidean division followed by reduction modulo a positive integer
can be computed from one remainder at the denominator-scaled modulus. -/
theorem ediv_emod_readout (n p q : ℤ) (hp : 0 < p) (hq : 0 < q) :
    (n / q) % p = (n % (p * q)) / q := by
  have hsplit := Int.ediv_mul_add_emod n (p * q)
  have hdecomp : n = (n / (p * q) * p) * q + n % (p * q) := by
    nlinarith only [hsplit]
  have hdiv : n / q = n / (p * q) * p + (n % (p * q)) / q := by
    calc
      n / q = ((n / (p * q) * p) * q + n % (p * q)) / q :=
        congrArg (fun z : ℤ => z / q) hdecomp
      _ = _ := Int.mul_add_ediv_right _ _ hq.ne'
  have hr0 : 0 ≤ n % (p * q) :=
    Int.emod_nonneg n (mul_pos hp hq).ne'
  have hr1 : n % (p * q) < p * q :=
    Int.emod_lt_of_pos n (mul_pos hp hq)
  have hquot0 : 0 ≤ (n % (p * q)) / q := Int.ediv_nonneg hr0 hq.le
  have hquot1 : (n % (p * q)) / q < p := Int.ediv_lt_of_lt_mul hq hr1
  rw [hdiv]
  simp [Int.add_emod, Int.mul_emod, Int.emod_eq_of_lt hquot0 hquot1]

/-- The zero residue occupies precisely the first denominator-sized block. -/
theorem ediv_emod_ne_zero_iff (n p q : ℤ) (hp : 0 < p) (hq : 0 < q) :
    (n / q) % p ≠ 0 ↔ q ≤ n % (p * q) := by
  rw [ediv_emod_readout n p q hp hq]
  have hr0 : 0 ≤ n % (p * q) :=
    Int.emod_nonneg n (mul_pos hp hq).ne'
  constructor
  · intro hnonzero
    by_contra hlt
    exact hnonzero (Int.ediv_eq_zero_of_lt hr0 (lt_of_not_ge hlt))
  · intro hlarge hzero
    have hone : 1 ≤ n % (p * q) / q := by
      apply (Int.le_ediv_iff_mul_le hq).2
      simpa only [one_mul] using hlarge
    omega

/-- Numerator of the exact half-up rounded lower endpoint. -/
def roundedNumerator (k : ℕ) : ℤ :=
  2 * (k.factorial : ℤ) * eulerNum (k * k) + (eulerDen (k * k) : ℤ)

/-- Positive denominator of the exact half-up rounded lower endpoint. -/
def roundedDenominator (k : ℕ) : ℤ :=
  2 * (eulerDen (k * k) : ℤ)

theorem roundedDenominator_pos (k : ℕ) : 0 < roundedDenominator k := by
  have h : 0 < (eulerDen (k * k) : ℤ) := by
    exact_mod_cast eulerDen_pos (k * k)
  dsimp [roundedDenominator]
  positivity

theorem roundedEuler_eq_quotient (k : ℕ) :
    roundedEuler k = roundedNumerator k / roundedDenominator k := rfl

/-- Exact finite residue extraction for the actual rounded Euler sequence. -/
theorem roundedEuler_emod_readout (k : ℕ) (p : ℤ) (hp : 0 < p) :
    roundedEuler k % p =
      (roundedNumerator k % (p * roundedDenominator k)) / roundedDenominator k := by
  exact ediv_emod_readout (roundedNumerator k) p (roundedDenominator k)
    hp (roundedDenominator_pos k)

/-- Executable arithmetic test; primality is not required for this definition. -/
def roundedResidueCheck (k : ℕ) (p : ℤ) : Bool :=
  decide (roundedDenominator k ≤ roundedNumerator k % (p * roundedDenominator k))

theorem roundedResidueCheck_iff (k : ℕ) (p : ℤ) (hp : 0 < p) :
    roundedResidueCheck k p = true ↔ roundedEuler k % p ≠ 0 := by
  change decide (roundedDenominator k ≤
    roundedNumerator k % (p * roundedDenominator k)) = true ↔
    (roundedNumerator k / roundedDenominator k) % p ≠ 0
  rw [decide_eq_true_eq]
  exact (ediv_emod_ne_zero_iff (roundedNumerator k) p
    (roundedDenominator k) hp (roundedDenominator_pos k)).symm

/-- A finite seed derived from the previously proved rounded value 121. -/
theorem roundedResidueCheck_five : roundedResidueCheck 5 5 = true := by
  apply (roundedResidueCheck_iff 5 5 (by norm_num)).2
  rw [Zeta7CarryWitness.roundedEuler_five]
  norm_num

end AttackOnZeta.Zeta7ResidueWitness
