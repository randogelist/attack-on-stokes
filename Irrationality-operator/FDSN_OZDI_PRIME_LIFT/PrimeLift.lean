import CX_01_OZDI.Spine.S02b_Separation

/-!
# FDSN_OZDI_PRIME_LIFT

Finite prime-coordinate interface for the numerical OZDI P-functional.
Only the prime-row independence hypothesis and its finite witness
consequence are exposed here.
-/

noncomputable section

namespace FDSNOZDIPrimeLift

open scoped BigOperators
open CX01OZDI

abbrev Index := CX01OZDI.Index
abbrev Poly := CX01OZDI.Poly

/-- OZDI logarithmic Dirichlet row evaluated at a prime. -/
noncomputable def ozdiArithmeticRow (i : Index) (p : Nat.Primes) : ℂ :=
  (((-Real.log (p.val : ℝ)) ^ i.2 : ℝ) : ℂ) /
    (p.val : ℂ) ^ (2 * i.1 + 3)

/-- Linear independence of the finite-coordinate prime rows. -/
def PrimeRowsIndependent : Prop :=
  LinearIndependent ℂ (fun i (p : Nat.Primes) => ozdiArithmeticRow i p)

/-- Every nonzero finite evaluated gradient is detected at some prime. -/
theorem exists_prime_nonzero_gradient_row
    (hRows : PrimeRowsIndependent) (P : Poly)
    (hgrad : ∃ i, gradient P i ≠ 0) :
    ∃ p : Nat.Primes,
      (∑ i ∈ P.vars, gradient P i * ozdiArithmeticRow i p) ≠ 0 := by
  classical
  by_contra hnone
  have hsum :
      ∑ i ∈ P.vars, gradient P i •
        (fun p : Nat.Primes => ozdiArithmeticRow i p) = 0 := by
    funext p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hz : (∑ i ∈ P.vars,
        gradient P i * ozdiArithmeticRow i p) = 0 := by
      by_contra hne
      exact hnone ⟨p, hne⟩
    exact hz
  obtain ⟨i, hi⟩ := hgrad
  have hiv : i ∈ P.vars := gradient_mem_vars P i hi
  have hzero :=
    (linearIndependent_iff'.mp hRows P.vars
      (fun j => gradient P j) hsum i hiv)
  exact hi hzero

/-- At the predecessor index p-1, the OZDI coefficient is exactly
the finite prime-row evaluation. -/
theorem coefficient_at_prime_predecessor (P : Poly) (p : Nat.Primes) :
    coefficient P (p.val - 1) =
      ∑ i ∈ P.vars, gradient P i * ozdiArithmeticRow i p := by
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
  push_cast
  unfold ozdiArithmeticRow
  -- Both sides are the same casted real-log coefficient.  Keep the
  -- real logarithm in its native field; no Complex.log conversion is
  -- needed for this predecessor identity.
  rfl

end FDSNOZDIPrimeLift
