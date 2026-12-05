import FrontierSuper.PrimeSpectrum
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Input-only conditional root

Only the receiving proofs are compiled. The sharp prime-power statistic is
defined here using the definitions in AHVRPNT main at
03d04eadf1a3f54943ee2020a54492f552deaab7:
AHVRPrimeArithmetic.lean, AHVRPrimeResponse.lean and AHVRPrimeReconstruction.lean.
No donor implementation is imported.

The cutoff convergence input is a receiving specialization, not a proof of
the adapter from the donor's compact-support statistic and completion.
ArithmeticHilbertVectorResolvent is upstream provenance; the two downstream
inputs AX02 and AX03 are supplied directly. No dummy proposition stands in
for the resolvent and no global research axiom is declared.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace FrontierSuper

def projectWidth (Y : ℕ) : ℝ :=
  (Real.sqrt (Real.log (Y : ℝ)))⁻¹

def projectResponsePoint (Y : ℕ) (t : ℝ) : ℂ :=
  ⟨1 / 2 + projectWidth Y, t⟩

def projectTwistCoeff (d : PrimitiveDyadic) (n : ℕ) : ℂ :=
  charValue d n * (ArithmeticFunction.vonMangoldt n : ℂ)

def projectPrimeSum (d : PrimitiveDyadic) (Y : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (Y + 1), LSeries.term (projectTwistCoeff d) s n

def projectCorrectedPrimeSum (d : PrimitiveDyadic) (Y : ℕ) (s : ℂ) : ℂ :=
  projectPrimeSum d Y s -
    (if d.q = 1 then (∫ u in (1 : ℝ)..(Y : ℝ), (u : ℂ) ^ (-s)) else 0)

def projectCompletionCorrection (d : PrimitiveDyadic) (s : ℂ) : ℂ := by
  classical
  let parity : ℂ := if d.char.Even then 0 else 1
  exact (if d.q = 1 then s⁻¹ else 0) +
    (Real.log ((d.q : ℝ) / Real.pi) : ℂ) / 2 +
    Complex.digamma ((s + parity) / 2) / 2

def projectApproxResponse (d : PrimitiveDyadic) (Y : ℕ) (t : ℝ) : ℝ :=
  (projectCompletionCorrection d (projectResponsePoint Y t) -
    projectCorrectedPrimeSum d Y (projectResponsePoint Y t)).re

/-- Sharp cutoff, moving abscissa and digamma correction from the pinned
AHVRPNT source; the receiving domain consists of primitive dyadic characters. -/
def projectPrimeStatistic : PrimeStatistic :=
  fun d Y f => Real.pi⁻¹ * ∫ t : ℝ, f t * projectApproxResponse d Y t

/-- The selected root: all nine active inputs are explicit theorem premises.
The AHVR resolvent (AX01) is upstream, so it is not included as a vacuous
tenth hypothesis when its two downstream interfaces are supplied directly. -/
theorem COLLATZ_FROM_PROJECT_INPUTS
    (family : CharacterFamily)
    (AX02 : AHVRPNT_CUTOFF projectPrimeStatistic)
    (AX03 : DYADIC_GRH)
    (AX04 : HADAMARD_FROM_DYADIC_GRH)
    (AX05 : HURWITZ_SCALAR_TRANSFER family)
    (AX06 : InverseBasinAmplification)
    (AX07 : BadRenewalPrefixWitness)
    (AX08 : GoodRenewalPrefixCutoff)
    (AX09 : FamilyComplete family)
    (AX10 : FRONTIER_SUPER_COFINAL (J family projectPrimeStatistic)) :
    Collatz :=
  FRONTIER_SUPER_COFINAL_IMPLIES_COLLATZ family projectPrimeStatistic
    AX09 AX07 AX08 AX06 AX02 AX03 AX04 AX05 AX10

end FrontierSuper

#check FrontierSuper.COLLATZ_FROM_PROJECT_INPUTS
