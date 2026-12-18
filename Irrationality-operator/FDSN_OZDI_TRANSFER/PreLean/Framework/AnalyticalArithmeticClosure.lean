import FDSN_OZDI_PRIME_LIFT.Equivalence
import FDSN_OZDI_TRANSFER.PreLean.AX_main

/-!
# OZDI analytical-arithmetic closure — PreLean parent checkpoint

This module makes the framework convergence node explicit.

Inputs:
* classical RH and cofinal QQRH, retained as analytical/scale interfaces;
* an FDSP2 prime-row donor, reduced to the exact common-factor form;
* FDSN prime derivation and extraction, imported through FDSN_OZDI_PRIME_LIFT;
* principal AHVRPNT reconstruction, whose exact source theorem is recorded
  in the companion specification and still needs package attachment.

Output:
* the canonical P-functional BoundaryBounded receiver;
* then FunctionalAnnihilation and numerical OZDI via the existing receiver.

No P-admission, BoundaryBounded, FunctionalAnnihilation or OZDI statement
is postulated as a CX. The synthesis proposition below is the open parent
theorem to be derived from the analytical/spectral/arithmetic sources.
-/ 

noncomputable section

namespace FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure

open CX01OZDI
open FDSNOZDIPrimeLift
open FDSNOZDITransfer.PreLean

/-- Generic common-factor principle.

If a fixed nonzero-or-zero scalar factor depending only on the prime
coordinate multiplies every row, linear independence of the deformed rows
implies linear independence of the undeformed rows. The implication needs
no nonvanishing hypothesis on the factor. -/
theorem linearIndependent_of_common_prime_factor
    {ι : Type*} {P : Type*}
    (w : P → ℂ) (f : ι → P → ℂ)
    (h : LinearIndependent ℂ (fun i p => w p * f i p)) :
    LinearIndependent ℂ (fun i p => f i p) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c hc i hi
  apply (linearIndependent_iff'.mp h s c ?_) i hi
  funext p
  have hp := congrFun hc p
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
  calc
    (∑ j ∈ s, c j * (w p * f j p))
        = ∑ j ∈ s, w p * (c j * f j p) := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = w p * ∑ j ∈ s, c j * f j p := by rw [Finset.mul_sum]
    _ = 0 := by rw [hp]; simp

/-- Interface to the FDSP2 selected positive-dilation prime rows.

For the intended instantiation:
  factor p = A_c(t₀ / p²),
  row i p = factor p * ozdiArithmeticRow i p.

The independent field is obtained by restricting the FDSP2 mixed-row
independence theorem to h=2k+3, fixed t₀>0, m=m and l=0.
-/
structure FDSP2PrimeRowDonor where
  factor : Nat.Primes → ℂ
  row : Index → Nat.Primes → ℂ
  common_factor : ∀ i p, row i p = factor p * ozdiArithmeticRow i p.val
  independent : LinearIndependent ℂ (fun i p => row i p)

/-- FDSP2 deformed-row independence transfers to the ordinary OZDI
prime rows because the deformation factor is common to every (k,m)
coordinate at a fixed prime. -/
theorem ozdiPrimeRowsIndependent_of_fdsp2
    (D : FDSP2PrimeRowDonor) :
    PrimeRowsIndependent := by
  unfold PrimeRowsIndependent
  apply linearIndependent_of_common_prime_factor D.factor
    (fun i p => ozdiArithmeticRow i p.val)
  have heq :
      (fun i p => D.row i p) =
        (fun i p => D.factor p * ozdiArithmeticRow i p.val) := by
    funext i p
    exact D.common_factor i p
  rw [← heq]
  exact D.independent

/-- All named framework inputs for the parent closure.

The FDSP2 donor is only the selected prime-row output, not the stronger
full FDSP2 hypertranscendence endpoint. FDSN's prime derivation and its
identity with the P-functional coefficient are imported theorems.
AHVRPNT principal reconstruction is a source theorem to be consumed in
the proof of the synthesis target, not a conjectural premise here.
-/
structure Inputs where
  classicalRH : ClassicalRH
  cofinalQQRH : CofinalQQRH
  fdsp2PrimeRows : FDSP2PrimeRowDonor

/-- The actual parent checkpoint: derive the canonical P-functional
boundary receiver from RH, the cofinal angular-scale representation,
FDSP2 prime-row independence, FDSN extraction, and the principal
AHVRPNT reconstruction.

This is a theorem goal, not an axiom and not a field of Inputs. Its proof
must attach and use the AHVRPNT principal moment/zero-counting source and
derive the relation-sensitive boundary estimate without assuming PFA.
-/
def OZDI_ANALYTICAL_ARITHMETIC_CLOSURE : Prop :=
  ∀ I : Inputs, BoundaryBounded

/-- Boundary boundedness implies annihilation through the existing
summability and scaled-boundary recovery theorems. -/
theorem functionalAnnihilation_of_boundaryBounded
    (hBoundary : BoundaryBounded) :
    FunctionalAnnihilation := by
  intro p hp z
  have hcoeff : ∀ n : ℕ, coefficient p n = 0 := by
    intro n
    exact coefficient_zero_of_bounded
      boundary_estimate_derived summability_derived
      hBoundary p hp n
  unfold PFunctional
  simp [hcoeff]

/-- The larger analytical-arithmetic checkpoint feeds the already
existing numerical P-functional receiver. -/
theorem ozdi_of_analytical_arithmetic_closure
    (hClosure : OZDI_ANALYTICAL_ARITHMETIC_CLOSURE)
    (I : Inputs) :
    _root_.OZDI.Statement :=
  (FDSNOZDITransfer.PreLean.ozdi_iff_functionalAnnihilation).2
    (functionalAnnihilation_of_boundaryBounded (hClosure I))

/-- The FDSP2/FDSN arithmetic witness is exposed separately from the
spectral synthesis obligation. -/
theorem selected_prime_rows
    (I : Inputs) :
    PrimeRowsIndependent :=
  ozdiPrimeRowsIndependent_of_fdsp2 I.fdsp2PrimeRows

#check linearIndependent_of_common_prime_factor
#check FDSP2PrimeRowDonor
#check ozdiPrimeRowsIndependent_of_fdsp2
#check Inputs
#check OZDI_ANALYTICAL_ARITHMETIC_CLOSURE
#check functionalAnnihilation_of_boundaryBounded
#check ozdi_of_analytical_arithmetic_closure
#check selected_prime_rows
#check FDSNOZDIPrimeLift.primeDerivation_eq_ozdiCoefficient

#print axioms linearIndependent_of_common_prime_factor
#print axioms ozdiPrimeRowsIndependent_of_fdsp2
#print axioms functionalAnnihilation_of_boundaryBounded
#print axioms ozdi_of_analytical_arithmetic_closure

end FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure
