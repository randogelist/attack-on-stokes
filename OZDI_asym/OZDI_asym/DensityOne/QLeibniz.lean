import OZDI_asym.DensityOne.Monomials
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Tactic.Ring

/-!
# Prime differentiation on the finite jet grid

Adapted from the prime Leibniz and prime criterion arguments of
FDSP2_HYPERTRANSCENDENCE. The ambient jet index set is infinite. We first
obtain the chain rule on all finite sets containing the induction witnesses,
then remove the indices outside the grid by vanishing of the partials.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

open MvPolynomial

private def primeMass (p : Nat.Primes) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = p.val then 1 else 0, if_neg p.property.ne_zero.symm⟩

private theorem primeMass_apply (p : Nat.Primes) (n : ℕ) :
    primeMass p n = if n = p.val then 1 else 0 := rfl

private theorem primeMass_mul_at_mul (p : Nat.Primes) (f : ArithmeticFunction ℂ) (n : ℕ) :
    (primeMass p * f) (p.val * n) = f n := by
  by_cases hn : n = 0
  · simp [hn]
  have hp : p.val ∈ (p.val * n).divisors :=
    Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, mul_ne_zero p.property.ne_zero hn⟩
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun a b => primeMass p a * f b,
    Finset.sum_eq_single_of_mem p.val hp]
  · rw [primeMass_apply, if_pos rfl, one_mul, Nat.mul_div_cancel_left _ p.property.pos]
  · intro i _ hi
    rw [primeMass_apply, if_neg hi, zero_mul]

private theorem primeMass_mul_of_not_dvd (p : Nat.Primes) (f : ArithmeticFunction ℂ)
    {n : ℕ} (hn : ¬ p.val ∣ n) : (primeMass p * f) n = 0 := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun a b => primeMass p a * f b]
  refine Finset.sum_eq_zero ?_
  intro i hi
  have hne : i ≠ p.val := by
    intro he
    subst i
    exact hn (Nat.dvd_of_mem_divisors hi)
  rw [primeMass_apply, if_neg hne, zero_mul]

private theorem primeMass_cancel (p : Nat.Primes) {f g : ArithmeticFunction ℂ}
    (h : primeMass p * f = primeMass p * g) : f = g := by
  apply ArithmeticFunction.ext
  intro n
  rw [← primeMass_mul_at_mul p f n, h, primeMass_mul_at_mul]

private def primeEuler (p : Nat.Primes) (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => (n.factorization p.val : ℂ) * f n, by simp⟩

private theorem primeEuler_apply (p : Nat.Primes) (f : ArithmeticFunction ℂ) (n : ℕ) :
    primeEuler p f n = (n.factorization p.val : ℂ) * f n := rfl

private theorem primeEuler_mul (p : Nat.Primes) (f g : ArithmeticFunction ℂ) :
    primeEuler p (f * g) = f * primeEuler p g + primeEuler p f * g := by
  apply ArithmeticFunction.ext
  intro n
  simp only [primeEuler_apply, ArithmeticFunction.add_apply, ArithmeticFunction.mul_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  obtain ⟨ha, hb⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hi
  have he := (Nat.mem_divisorsAntidiagonal.mp hi).1
  rw [← he, Nat.factorization_mul ha hb, Finsupp.add_apply, Nat.cast_add]
  ring

private def primePartial (p : Nat.Primes) : ArithmeticFunction ℂ →ₗ[ℂ] ArithmeticFunction ℂ where
  toFun f := ⟨fun n => primeEuler p f (p.val * n), by simp⟩
  map_add' f g := by
    apply ArithmeticFunction.ext
    intro n
    change primeEuler p (f + g) (p.val * n) =
      primeEuler p f (p.val * n) + primeEuler p g (p.val * n)
    simp only [primeEuler_apply, ArithmeticFunction.add_apply, mul_add]
  map_smul' c f := by
    apply ArithmeticFunction.ext
    intro n
    change primeEuler p (c • f) (p.val * n) = c • primeEuler p f (p.val * n)
    simp only [primeEuler_apply, ArithmeticFunction.smul_map, smul_eq_mul]
    exact mul_left_comm _ _ _

private theorem primeMass_mul_primePartial (p : Nat.Primes) (f : ArithmeticFunction ℂ) :
    primeMass p * primePartial p f = primeEuler p f := by
  apply ArithmeticFunction.ext
  intro n
  by_cases hn : p.val ∣ n
  · obtain ⟨k, rfl⟩ := hn
    change (primeMass p * primePartial p f) (p.val * k) = primePartial p f k
    exact primeMass_mul_at_mul p (primePartial p f) k
  · rw [primeMass_mul_of_not_dvd p _ hn, primeEuler_apply,
      Nat.factorization_eq_zero_of_not_dvd hn, Nat.cast_zero, zero_mul]

private theorem primePartial_mul (p : Nat.Primes) (f g : ArithmeticFunction ℂ) :
    primePartial p (f * g) = f * primePartial p g + g * primePartial p f := by
  apply primeMass_cancel p
  rw [primeMass_mul_primePartial, primeEuler_mul, mul_add,
    mul_left_comm (primeMass p) f, mul_left_comm (primeMass p) g,
    primeMass_mul_primePartial, primeMass_mul_primePartial,
    mul_comm (primeEuler p f) g]

/-- Pull the prime Euler derivative back by multiplication by p. -/
def primeShift (p : Nat.Primes) (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  primePartial p f

theorem primeShift_apply (p : Nat.Primes) (f : ArithmeticFunction ℂ) (n : ℕ) :
    primeShift p f n = ((p.val * n).factorization p.val : ℂ) * f (p.val * n) := rfl

theorem primeShift_one (p : Nat.Primes) (f : ArithmeticFunction ℂ) :
    primeShift p f 1 = f p.val := by
  rw [primeShift_apply, mul_one, p.property.factorization_self, Nat.cast_one, one_mul]

private abbrev PrimeAF := ArithmeticFunction ℂ

private def coeffAt (n : ℕ) : PrimeAF →+ ℂ where
  toFun a := a n
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem finite_chain (f : Index → PrimeAF)
    (D : PrimeAF →ₗ[ℂ] PrimeAF) (hd : ∀ a b, D (a * b) = a * D b + b * D a)
    (P : Test) :
    ∃ u : Finset Index, ∀ s : Finset Index, u ⊆ s →
      D (aeval f P) = ∑ i ∈ s, aeval f (pderiv i P) * D (f i) := by
  classical
  have hone : D 1 = 0 := by
    have he : D 1 + 0 = D 1 + D 1 := by
      simpa only [one_mul, add_zero] using hd 1 1
    exact (add_left_cancel he).symm
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨∅, ?_⟩
    intro s _
    simp only [aeval_C, Algebra.algebraMap_eq_smul_one, map_smul, hone,
      smul_zero, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
  | add P Q ihP ihQ =>
    obtain ⟨u, hu⟩ := ihP
    obtain ⟨v, hv⟩ := ihQ
    refine ⟨u ∪ v, ?_⟩
    intro s hs
    have hu' := hu s (by
      intro i hi
      exact hs (Finset.mem_union_left _ hi))
    have hv' := hv s (by
      intro i hi
      exact hs (Finset.mem_union_right _ hi))
    simp only [map_add, hu', hv', add_mul, Finset.sum_add_distrib]
  | mul_X P j ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨insert j u, ?_⟩
    intro s hs
    have hj : j ∈ s := hs (Finset.mem_insert_self _ _)
    have hu' := hu s (by
      intro i hi
      exact hs (Finset.mem_insert_of_mem hi))
    simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib]
    rw [hd, hu', add_comm, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro i _
      ac_rfl
    · rw [Finset.sum_eq_single_of_mem j hj]
      · rw [pderiv_X_self, map_one, mul_one]
      · intro i _ hne
        rw [pderiv_X_of_ne (Ne.symm hne), map_zero, mul_zero, zero_mul]

private theorem grid_chain (p : Nat.Primes) (t : ℕ) (P : Test) (hp : P.vars ⊆ grid t) :
    primePartial p (aeval jetAF P) =
      ∑ i ∈ grid t, aeval jetAF (pderiv i P) * primePartial p (jetAF i) := by
  obtain ⟨u, hu⟩ := finite_chain jetAF (primePartial p) (primePartial_mul p) P
  rw [hu (u ∪ grid t) Finset.subset_union_left]
  symm
  refine Finset.sum_subset Finset.subset_union_right ?_
  intro i _ hi
  have hn : i ∉ P.vars := fun h => hi (hp h)
  rw [pderiv_eq_zero_of_notMem_vars hn, map_zero, zero_mul]

/-- Exact coefficient at the multiple p*n, including the prime multiplicity. -/
theorem jet_prime_chain (p : Nat.Primes) (t : ℕ) (P : Test)
    (hp : P.vars ⊆ grid t) (n : ℕ) :
    ((p.val * n).factorization p.val : ℂ) * coefficients P (p.val * n) =
      ∑ i ∈ grid t, (coefficients (MvPolynomial.pderiv i P) * primeShift p (jetAF i)) n := by
  have h := congrArg (coeffAt n) (grid_chain p t P hp)
  rw [map_sum] at h
  exact h

end Secondgen.Admission.OZDIAsym.DensityOne

end
