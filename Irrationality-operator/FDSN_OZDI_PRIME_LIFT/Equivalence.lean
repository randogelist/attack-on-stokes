import FDSN_OZDI_PRIME_LIFT.PrimeLift
import FDSN_OZDI_TRANSFER.PreLean.Spine.StructuralEquivalence

/-!
# Equivalence layer for FDSN_OZDI_PRIME_LIFT

This file formalizes two genuine equivalences:
1. prime-row linear independence iff finite prime-witness completeness;
2. numerical OZDI iff P-functional annihilation (reused from the
   already native-compiled receiver).

It also proves the one-way adapter from prime-row independence to
detection of every nonzero evaluated OZDI gradient.

It deliberately does NOT assert that prime-row independence is
equivalent to numerical OZDI. Those propositions live in different
algebras and no reverse transfer has been established.
-/

noncomputable section

namespace FDSNOZDIPrimeLift

open scoped BigOperators
open CX01OZDI

/-- No nonzero finitely supported coefficient vector annihilates
all prime-coordinate rows. -/
def PrimeWitnessComplete : Prop :=
  ∀ s : Finset Index, ∀ c : Index → ℂ,
    (∀ p : Nat.Primes,
      (∑ i ∈ s, c i * ozdiArithmeticRow i p.val) = 0) →
    ∀ i ∈ s, c i = 0

/-- Every nonzero finite coefficient vector is detected by at least
one prime coordinate. -/
def PrimeWitnessProperty : Prop :=
  ∀ s : Finset Index, ∀ c : Index → ℂ,
    (∃ i ∈ s, c i ≠ 0) →
    ∃ p : Nat.Primes,
      (∑ i ∈ s, c i * ozdiArithmeticRow i p.val) ≠ 0

/-- The FDSN prime-row linear-independence condition is exactly the
finite prime-witness completeness condition. -/
theorem primeRowsIndependent_iff_witnessComplete :
    PrimeRowsIndependent ↔ PrimeWitnessComplete := by
  classical
  rw [PrimeRowsIndependent, linearIndependent_iff']
  constructor
  · intro h s c hsum i hi
    have hfun :
        (∑ i ∈ s, c i •
          (fun p : Nat.Primes => ozdiArithmeticRow i p.val)) = 0 := by
      funext p
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hsum p
    exact h s c hfun i hi
  · intro h s c hsum i hi
    apply h s c ?_ i hi
    intro p
    have hp := congrFun hsum p
    simpa [Pi.smul_apply, smul_eq_mul] using hp

/-- The no-annihilator formulation is equivalent to the existential
prime-witness formulation. -/
theorem witnessComplete_iff_witnessProperty :
    PrimeWitnessComplete ↔ PrimeWitnessProperty := by
  classical
  constructor
  · intro h s c hc
    by_contra hnone
    have hzero : ∀ p : Nat.Primes,
        (∑ i ∈ s, c i * ozdiArithmeticRow i p.val) = 0 := by
      intro p
      by_contra hp
      exact hnone ⟨p, hp⟩
    obtain ⟨i, hi, hci⟩ := hc
    exact hci (h s c hzero i hi)
  · intro h s c hzero i hi
    by_contra hci
    obtain ⟨p, hp⟩ := h s c ⟨i, hi, hci⟩
    exact hp (hzero p)

/-- Canonical equivalence: prime-row independence iff every nonzero
finite coefficient vector has a prime witness. -/
theorem primeRowsIndependent_iff_primeWitnessProperty :
    PrimeRowsIndependent ↔ PrimeWitnessProperty :=
  primeRowsIndependent_iff_witnessComplete.trans
    witnessComplete_iff_witnessProperty

/-- The FDSN prime-row condition detects every nonzero finite
evaluated OZDI gradient. -/
theorem primeRowsIndependent_implies_gradientDetection
    (hRows : PrimeRowsIndependent) :
    ∀ P : Poly, (∃ i, gradient P i ≠ 0) →
      ∃ p : Nat.Primes,
        (∑ i ∈ P.vars, gradient P i * ozdiArithmeticRow i p.val) ≠ 0 := by
  intro P hgrad
  exact exists_prime_nonzero_gradient_row hRows P hgrad

/-- The prime derivation records the same witness as the OZDI
coefficient at the predecessor index. -/
theorem primeDerivation_witness_is_coefficient
    (P : Poly) (p : Nat.Primes) :
    primeDerivation p (gradientArithmeticFunction P) 1 =
      coefficient P (p.val - 1) :=
  primeDerivation_eq_ozdiCoefficient P p

/-- Relation-sensitive FDSN receiver: every numerical polynomial
relation is annihilated by every FDSN prime derivation applied to its
finite evaluated-gradient arithmetic function. -/
def FDSNRelationAnnihilation : Prop :=
  ∀ P : Poly, Relation P →
    ∀ p : Nat.Primes,
      primeDerivation p (gradientArithmeticFunction P) 1 = 0

/-- Under prime-row independence, FDSN relation-annihilation is
equivalent to the P-functional FunctionalAnnihilation receiver.

Forward direction: if all prime derivations vanish on a relation,
prime-row independence forces every evaluated gradient coordinate
to vanish; hence every P-functional coefficient vanishes.

Reverse direction: P-functional annihilation gives boundary
boundedness, coefficient recovery makes every coefficient vanish,
and the exact prime-derivation identity gives the FDSN receiver. -/
theorem fdsnRelationAnnihilation_iff_functionalAnnihilation
    (hRows : PrimeRowsIndependent) :
    FDSNRelationAnnihilation ↔ FunctionalAnnihilation := by
  constructor
  · intro hF P hP z
    have hgrad : ∀ i, gradient P i = 0 := by
      intro i
      by_contra hi
      obtain ⟨p, hp⟩ :=
        exists_prime_nonzero_gradient_row hRows P ⟨i, hi⟩
      have hzero :=
        hF P hP p
      rw [primeDerivation_eq_ozdiCoefficient] at hzero
      rw [coefficient_at_prime_predecessor] at hzero
      exact hp hzero
    have hcoeff : ∀ n, coefficient P n = 0 := by
      intro n
      unfold coefficient
      apply Finset.sum_eq_zero
      intro i hi
      simp [hgrad i]
    intro z
    simp [PFunctional, hcoeff]
  · intro hA P hP p
    have hBound : BoundaryBounded :=
      bounded_of_rigidity (rigidity_of_annihilation hA)
    have hcoeff : coefficient P (p.val - 1) = 0 :=
      coefficient_zero_of_bounded
        boundary_estimate_derived
        summability_derived
        hBound P hP (p.val - 1)
    rw [← primeDerivation_eq_ozdiCoefficient]
    exact hcoeff

/-- With the exact prime-row condition, all three receiver
formulations are equivalent. -/
theorem fdsnRelationAnnihilation_iff_functionalAnnihilation_iff_OZDI
    (hRows : PrimeRowsIndependent) :
    FDSNRelationAnnihilation ↔
      FunctionalAnnihilation ∧ OZDI.Statement := by
  constructor
  · intro hF
    have hA :=
      (fdsnRelationAnnihilation_iff_functionalAnnihilation hRows).1 hF
    exact ⟨hA, (numericalOZDI_iff_functionalAnnihilation).2 hA⟩
  · rintro ⟨hA, _hOZDI⟩
    exact (fdsnRelationAnnihilation_iff_functionalAnnihilation hRows).2 hA

/-- The independently compiled numerical receiver equivalence. -/
theorem numericalOZDI_iff_functionalAnnihilation :
    OZDI.Statement ↔ FunctionalAnnihilation :=
  FDSNOZDITransfer.PreLean.ozdi_iff_functionalAnnihilation

end FDSNOZDIPrimeLift
