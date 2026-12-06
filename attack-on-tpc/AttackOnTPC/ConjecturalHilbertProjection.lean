import AttackOnTPC.ConjecturalProjectionCore
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators
open AttackOnTPC.TraceReceiver
open AttackOnTPC.SignedMinorArc

namespace AttackOnTPC.ConjecturalClosure

/-!
Exhaustive Fourier projection on the fixed positive-cosine region. The
dictionary and its finite sections are independent of primes and readouts.
For every cutoff N the signal is a finite polynomial, so every budget k >= N
captures it exactly. No density theorem or rate estimate is needed for this
finite capture statement.

The Hilbert projection and Pythagorean identities use Mathlib's native
starProjection. The weighted L2 realization and the equivalence of the two
circle partitions remain explicit classical analytic inputs. The original
CircleCoefficientIdentity also remains explicit. No research axiom is
declared here.
-/

def fourierMode (n : ℕ) (α : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * (n : ℝ) * α : ℝ) : ℂ) * Complex.I)

def fourierPolynomial (c : ℕ → ℂ) (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), c n * fourierMode n α

def primeFourierCoeff (A : ℕ → ℝ) (n : ℕ) : ℂ :=
  ((primeGate A n * Real.log (n : ℝ) : ℝ) : ℂ)

theorem primeFourierPolynomial_eq_weightedSignal (A : ℕ → ℝ) (N : ℕ) :
    fourierPolynomial (primeFourierCoeff A) N = weightedSignal A N := rfl

/-- A fixed positive region, distinct from the older N-dependent major cells. -/
def positiveCosineRegion : Set ℝ :=
  Set.Icc (0 : ℝ) 1 ∩ {α : ℝ | 0 ≤ Real.cos (4 * Real.pi * α)}

def positiveCosineEnergy (A : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∫ α in positiveCosineRegion, circleIntegrand A N α

/-- All negative-cosine contributions remain in this signed complement. -/
def signedCosineComplement (A : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∫ α in Set.Icc (0 : ℝ) 1 \ positiveCosineRegion, circleIntegrand A N α

/-- Classical partition identity only; it asserts no correlation growth. -/
def PositiveCosinePartition (A : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, majorContribution A N + minorContribution A N =
    signedCosineComplement A N + positiveCosineEnergy A N

section FiniteHilbertSections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def finiteFourierSection (e : ℕ → H) (k : ℕ) : Submodule ℂ H :=
  Submodule.span ℂ (Set.range (fun n : Fin (k + 1) => e n.val))

instance finiteFourierSection_finiteDimensional (e : ℕ → H) (k : ℕ) :
    FiniteDimensional ℂ (finiteFourierSection e k) :=
  FiniteDimensional.span_of_finite ℂ
    (Set.finite_range (fun n : Fin (k + 1) => e n.val))

instance finiteFourierSection_completeSpace (e : ℕ → H) (k : ℕ) :
    CompleteSpace (finiteFourierSection e k) :=
  FiniteDimensional.complete ℂ (finiteFourierSection e k)

theorem dictionary_mem_finiteFourierSection (e : ℕ → H)
    {n k : ℕ} (hn : n ≤ k) : e n ∈ finiteFourierSection e k := by
  apply Submodule.subset_span
  exact ⟨⟨n, by omega⟩, rfl⟩

theorem finiteFourierSection_mono (e : ℕ → H)
    {j k : ℕ} (hjk : j ≤ k) :
    finiteFourierSection e j ≤ finiteFourierSection e k := by
  apply Submodule.span_mono
  rintro x ⟨n, rfl⟩
  exact ⟨⟨n.val, by have hn := n.isLt; omega⟩, rfl⟩

def hilbertFourierPolynomial (e : ℕ → H) (c : ℕ → ℂ) (N : ℕ) : H :=
  ∑ n ∈ Finset.range (N + 1), c n • e n

def hilbertPrimeSignal (e : ℕ → H) (A : ℕ → ℝ) (N : ℕ) : H :=
  hilbertFourierPolynomial e (primeFourierCoeff A) N

theorem hilbertFourierPolynomial_mem_section (e : ℕ → H) (c : ℕ → ℂ)
    {N k : ℕ} (hNk : N ≤ k) :
    hilbertFourierPolynomial e c N ∈ finiteFourierSection e k := by
  unfold hilbertFourierPolynomial
  apply Submodule.sum_mem
  intro n hn
  exact (finiteFourierSection e k).smul_mem _
    (dictionary_mem_finiteFourierSection e (by
      have h := Finset.mem_range.mp hn
      omega))

def projectedPrimeSignal (e : ℕ → H) (A : ℕ → ℝ) (N k : ℕ) : H :=
  (finiteFourierSection e k).starProjection (hilbertPrimeSignal e A N)

def hilbertProjectionError (e : ℕ → H) (A : ℕ → ℝ) (N k : ℕ) : ℝ :=
  ‖hilbertPrimeSignal e A N - projectedPrimeSignal e A N k‖ ^ 2

theorem hilbertProjectionError_nonneg (e : ℕ → H) (A : ℕ → ℝ) (N k : ℕ) :
    0 ≤ hilbertProjectionError e A N k := sq_nonneg _

theorem projectedPrimeSignal_eq_of_budget (e : ℕ → H) (A : ℕ → ℝ)
    {N k : ℕ} (hNk : N ≤ k) :
    projectedPrimeSignal e A N k = hilbertPrimeSignal e A N := by
  apply Submodule.starProjection_eq_self_iff.mpr
  exact hilbertFourierPolynomial_mem_section e (primeFourierCoeff A) hNk

theorem hilbertProjectionError_eq_zero_of_budget (e : ℕ → H) (A : ℕ → ℝ)
    {N k : ℕ} (hNk : N ≤ k) : hilbertProjectionError e A N k = 0 := by
  simp only [hilbertProjectionError, projectedPrimeSignal_eq_of_budget e A hNk,
    sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

theorem HILBERT_FOURIER_PYTHAGORAS (e : ℕ → H) (A : ℕ → ℝ) (N k : ℕ) :
    ‖hilbertPrimeSignal e A N‖ ^ 2 =
      ‖projectedPrimeSignal e A N k‖ ^ 2 + hilbertProjectionError e A N k := by
  simpa only [projectedPrimeSignal, hilbertProjectionError,
    Submodule.starProjection_orthogonal_val] using
    (Submodule.norm_sq_eq_add_norm_sq_starProjection
      (hilbertPrimeSignal e A N) (finiteFourierSection e k))

/-- Exact positive-cosine weighted norm for every finite complex Fourier
polynomial. This is a geometric realization, with no arithmetic-growth field. -/
def FourierNormRealization (e : ℕ → H) : Prop :=
  ∀ (c : ℕ → ℂ) (N : ℕ), ‖hilbertFourierPolynomial e c N‖ ^ 2 =
    ∫ α in positiveCosineRegion,
      ‖fourierPolynomial c N α‖ ^ 2 * Real.cos (4 * Real.pi * α)

theorem hilbertPrimeSignal_norm_sq (e : ℕ → H) (A : ℕ → ℝ)
    (hNorm : FourierNormRealization e) (N : ℕ) :
    ‖hilbertPrimeSignal e A N‖ ^ 2 = positiveCosineEnergy A N := by
  simpa only [hilbertPrimeSignal, positiveCosineEnergy, circleIntegrand,
    primeFourierPolynomial_eq_weightedSignal] using hNorm (primeFourierCoeff A) N

def hilbertProjectedResidual (e : ℕ → H) (A : ℕ → ℝ) (N k : ℕ) : ℝ :=
  signedCosineComplement A N + ‖projectedPrimeSignal e A N k‖ ^ 2

theorem HILBERT_CORRELATION_DECOMPOSITION (e : ℕ → H) (A : ℕ → ℝ)
    (hCircle : CircleCoefficientIdentity A) (hPartition : PositiveCosinePartition A)
    (hNorm : FourierNormRealization e) (N k : ℕ) :
    weightedCorrelation A N =
      hilbertProjectedResidual e A N k + hilbertProjectionError e A N k := by
  calc
    _ = signedCosineComplement A N + positiveCosineEnergy A N :=
      (hCircle N).trans (hPartition N)
    _ = signedCosineComplement A N + ‖hilbertPrimeSignal e A N‖ ^ 2 := by
      rw [hilbertPrimeSignal_norm_sq e A hNorm N]
    _ = _ := by
      rw [HILBERT_FOURIER_PYTHAGORAS e A N k]
      unfold hilbertProjectedResidual
      ring

theorem HILBERT_PROJECTION_LOWER_BOUND (e : ℕ → H) (A : ℕ → ℝ)
    (hCircle : CircleCoefficientIdentity A) (hPartition : PositiveCosinePartition A)
    (hNorm : FourierNormRealization e) :
    ProjectionLowerBound A (hilbertProjectedResidual e A) := by
  intro N k
  have h := HILBERT_CORRELATION_DECOMPOSITION e A hCircle hPartition hNorm N k
  have hNonneg := hilbertProjectionError_nonneg e A N k
  linarith

theorem HILBERT_PROJECTED_RESIDUAL_EQ_CORRELATION (e : ℕ → H) (A : ℕ → ℝ)
    (hCircle : CircleCoefficientIdentity A) (hPartition : PositiveCosinePartition A)
    (hNorm : FourierNormRealization e) (N k : ℕ) (hNk : N ≤ k) :
    hilbertProjectedResidual e A N k = weightedCorrelation A N := by
  have h := HILBERT_CORRELATION_DECOMPOSITION e A hCircle hPartition hNorm N k
  rw [hilbertProjectionError_eq_zero_of_budget e A hNk, add_zero] at h
  exact h.symm

theorem HILBERT_DIAGONAL_CAPTURE (e : ℕ → H) (A : ℕ → ℝ)
    (hCircle : CircleCoefficientIdentity A) (hPartition : PositiveCosinePartition A)
    (hNorm : FourierNormRealization e) (N : ℕ) :
    hilbertProjectedResidual e A N N = weightedCorrelation A N :=
  HILBERT_PROJECTED_RESIDUAL_EQ_CORRELATION e A hCircle hPartition hNorm N N le_rfl

theorem HILBERT_FINITE_EXACT_CAPTURE (e : ℕ → H) (A : ℕ → ℝ)
    (hCircle : CircleCoefficientIdentity A) (hPartition : PositiveCosinePartition A)
    (hNorm : FourierNormRealization e) :
    FiniteExactProjectionCapture A (hilbertProjectedResidual e A) :=
  fun N => ⟨N, HILBERT_DIAGONAL_CAPTURE e A hCircle hPartition hNorm N⟩

theorem TPC_IFF_HILBERT_PROJECTION_EXCESS (e : ℕ → H) (A : ℕ → ℝ)
    (hA : ExactRatioReadout A) (hCircle : CircleCoefficientIdentity A)
    (hPartition : PositiveCosinePartition A) (hNorm : FourierNormRealization e) :
    TwinPrimeConjecture ↔ CofinalProjectionExcess A (hilbertProjectedResidual e A) :=
  TPC_IFF_PROJECTION_EXCESS_OF_FINITE_CAPTURE A hA (hilbertProjectedResidual e A)
    (HILBERT_PROJECTION_LOWER_BOUND e A hCircle hPartition hNorm)
    (HILBERT_FINITE_EXACT_CAPTURE e A hCircle hPartition hNorm)

end FiniteHilbertSections

/-- The literal positive-cosine weighted L2 space. -/
def positiveCosineMeasure : Measure ℝ :=
  (volume.restrict positiveCosineRegion).withDensity
    (fun α : ℝ => ENNReal.ofReal (Real.cos (4 * Real.pi * α)))

abbrev PositiveCosineLp := Lp ℂ 2 positiveCosineMeasure

def FourierModesMemLp : Prop :=
  ∀ n : ℕ, MemLp (fourierMode n) 2 positiveCosineMeasure

def concreteFourierDictionary (hModes : FourierModesMemLp) (n : ℕ) :
    PositiveCosineLp := (hModes n).toLp (fourierMode n)

/-- Only classical analytic realization obligations: actual Fourier-mode
membership, the weighted L2 norm formula, and the equality of circle
partitions. It contains no prime-pair positivity or TPC assumption. -/
structure PositiveCosineL2Realization : Prop where
  modes : FourierModesMemLp
  norm_identity : FourierNormRealization (concreteFourierDictionary modes)
  partition : ∀ A : ℕ → ℝ, PositiveCosinePartition A

def concreteProjectedResidual (L : PositiveCosineL2Realization)
    (A : ℕ → ℝ) (N k : ℕ) : ℝ :=
  hilbertProjectedResidual (concreteFourierDictionary L.modes) A N k

theorem CONCRETE_L2_CAPTURE_OF_BUDGET (L : PositiveCosineL2Realization)
    (A : ℕ → ℝ) (hCircle : CircleCoefficientIdentity A)
    (N k : ℕ) (hNk : N ≤ k) :
    concreteProjectedResidual L A N k = weightedCorrelation A N :=
  HILBERT_PROJECTED_RESIDUAL_EQ_CORRELATION (concreteFourierDictionary L.modes) A
    hCircle (L.partition A) L.norm_identity N k hNk

theorem CONCRETE_L2_DIAGONAL_CAPTURE (L : PositiveCosineL2Realization)
    (A : ℕ → ℝ) (hCircle : CircleCoefficientIdentity A) (N : ℕ) :
    concreteProjectedResidual L A N N = weightedCorrelation A N :=
  CONCRETE_L2_CAPTURE_OF_BUDGET L A hCircle N N le_rfl

theorem TPC_IFF_CONCRETE_L2_PROJECTION (L : PositiveCosineL2Realization)
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (hCircle : CircleCoefficientIdentity A) :
    TwinPrimeConjecture ↔ CofinalProjectionExcess A (concreteProjectedResidual L A) :=
  TPC_IFF_HILBERT_PROJECTION_EXCESS (concreteFourierDictionary L.modes) A
    hA hCircle (L.partition A) L.norm_identity

end AttackOnTPC.ConjecturalClosure
