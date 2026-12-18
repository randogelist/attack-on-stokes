import CX_01_OZDI.Spine.S02b_Separation
import FDSN_ARITHMETICS.Spine.PrimeDerivations
import FDSN_ARITHMETICS.Spine.ArithmeticCriterion

/-!
# FDSN_OZDI_PRIME_LIFT

The module isolates the common prime-coordinate layer between
FDSN_ARITHMETICS and the numerical OZDI P-functional.

The row-independence theorem is kept as an explicit hypothesis at this
stage. The B-Tier file gives its unconditional asymptotic proof, which
is the remaining theorem to formalize.
-/

noncomputable section

namespace FDSNOZDIPrimeLift

open scoped BigOperators
open CX01OZDI
open NumberTheory.FrontdoorSpecialisation2.Hyper
open NumberTheory.FrontdoorSpecialisation2.FDSNArithmetics

abbrev Index := CX01OZDI.Index
abbrev Poly := CX01OZDI.Poly

/-- Arithmetic-function row whose prime coordinates are the OZDI
logarithmic Dirichlet rows. It is supported on integers n ≥ 2. -/
noncomputable def ozdiArithmeticRow (i : Index) :
    ArithmeticFunction ℂ :=
  ⟨fun n =>
    if 2 ≤ n then
      ((((-Real.log (n : ℝ)) ^ i.2 : ℝ) : ℂ) /
        (n : ℂ) ^ (2 * i.1 + 3)
    else 0,
    by simp⟩

/-- Exact prime-coordinate row family required by the FDSN criterion. -/
def PrimeRowsIndependent : Prop :=
  LinearIndependent ℂ
    (fun i (p : Nat.Primes) => ozdiArithmeticRow i p.val)

/-- Once the OZDI row-independence lemma is supplied, the existing
FDSN prime criterion yields algebraic independence in the
Dirichlet-convolution algebra. -/
theorem arithmeticRows_algebraicIndependent
    (hRows : PrimeRowsIndependent) :
    AlgebraicIndependent ℂ ozdiArithmeticRow :=
  FDSN_ARITHMETICS_PRIME_CRITERION ozdiArithmeticRow hRows

/-- A nonzero finite evaluated gradient is detected at a prime by
linear independence of the OZDI prime rows. -/
theorem exists_prime_nonzero_gradient_row
    (hRows : PrimeRowsIndependent) (P : Poly)
    (hgrad : ∃ i, gradient P i ≠ 0) :
    ∃ p : Nat.Primes,
      (∑ i ∈ P.vars, gradient P i * ozdiArithmeticRow i p.val) ≠ 0 := by
  classical
  by_contra hnone
  have hsum :
      ∑ i ∈ P.vars, gradient P i •
        (fun p : Nat.Primes => ozdiArithmeticRow i p.val) = 0 := by
    funext p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hz := hnone p
    simpa using hz
  obtain ⟨i, hi⟩ := hgrad
  have hiv : i ∈ P.vars := gradient_mem_vars P i hi
  have hzero :=
    (linearIndependent_iff'.mp hRows P.vars
      (fun j => gradient P j) hsum i hiv)
  exact hi hzero

/-- The finite gradient packaged as one arithmetic function. -/
noncomputable def gradientArithmeticFunction (P : Poly) :
    ArithmeticFunction ℂ :=
  ∑ i ∈ P.vars, gradient P i • ozdiArithmeticRow i

/-- FDSN's chosen prime derivation evaluates the gradient arithmetic
function at the corresponding prime coordinate. -/
theorem primeDerivation_gradient_extract
    (P : Poly) (p : Nat.Primes) :
    primeDerivation p (gradientArithmeticFunction P) 1 =
      ∑ i ∈ P.vars, gradient P i * ozdiArithmeticRow i p.val := by
  rw [primeDerivation_extract]
  simp [gradientArithmeticFunction, map_sum, map_smul]

/-- Consequently, under the prime-row independence hypothesis, some
FDSN derivation detects every nonzero evaluated gradient. -/
theorem exists_prime_derivation_detects_gradient
    (hRows : PrimeRowsIndependent) (P : Poly)
    (hgrad : ∃ i, gradient P i ≠ 0) :
    ∃ p : Nat.Primes,
      primeDerivation p (gradientArithmeticFunction P) 1 ≠ 0 := by
  obtain ⟨p, hp⟩ := exists_prime_nonzero_gradient_row hRows P hgrad
  exact ⟨p, by rw [primeDerivation_gradient_extract]; exact hp⟩


/-- Evaluation of an OZDI arithmetic row at a prime is its defining
logarithmic prime coordinate. -/
theorem ozdiArithmeticRow_at_prime (i : Index) (p : Nat.Primes) :
    ozdiArithmeticRow i p.val =
      ((((-Real.log (p.val : ℝ)) ^ i.2 : ℝ) : ℂ) /
        (p.val : ℂ) ^ (2 * i.1 + 3)) := by
  have hp : 2 ≤ p.val := p.property.two_le
  simp [ozdiArithmeticRow, hp]

/-- At the predecessor index p-1, the OZDI coefficient is exactly
the finite prime-row evaluation. -/
theorem coefficient_at_prime_predecessor (P : Poly) (p : Nat.Primes) :
    coefficient P (p.val - 1) =
      ∑ i ∈ P.vars, gradient P i * ozdiArithmeticRow i p.val := by
  classical
  have hp1 : 1 ≤ p.val :=
    Nat.one_le_iff_ne_zero.mpr p.property.ne_zero
  have hnat : p.val - 1 + 1 = p.val := Nat.sub_add_cancel hp1
  have hreal :
      ((p.val - 1 : ℕ) : ℝ) + 1 = (p.val : ℝ) := by
    exact_mod_cast hnat
  have hcomplex :
      ((p.val - 1 : ℕ) : ℂ) + 1 = (p.val : ℂ) := by
    exact_mod_cast hnat
  unfold coefficient
  apply Finset.sum_congr rfl
  intro i hi
  rw [hreal, hcomplex]
  rw [ozdiArithmeticRow_at_prime]
  push_cast
  ring

/-- The FDSN derivation extraction value is literally the OZDI
P-functional coefficient at the corresponding prime predecessor. -/
theorem primeDerivation_eq_ozdiCoefficient
    (P : Poly) (p : Nat.Primes) :
    primeDerivation p (gradientArithmeticFunction P) 1 =
      coefficient P (p.val - 1) := by
  rw [primeDerivation_gradient_extract,
    ← coefficient_at_prime_predecessor]

end FDSNOZDIPrimeLift
