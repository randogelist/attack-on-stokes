import LanglandsAssembly.AHVRPNTSharpCutoffDuality
import LanglandsAssembly.PoissonLelongTopLevel

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology BigOperators Interval
open LanglandsAssembly
open LanglandsAssembly.AHVRPNTSharpCutoff
open LanglandsAssembly.PoissonLelongTopLevel

namespace RamanujansPackage

/-!
The literal source hypothesis is the existing primitive-character sharp
reconstruction proposition, passed as an argument, not its selected axiom.
The receiver is initially for unramified finite places over Q.
-/

abbrev AHVRPNT : Prop := AHVRPNT_UNCONDITIONAL

/-- Arithmetic data of one Rankin--Selberg self-convolution. The coefficient
sequence and archimedean data must be identified with the actual L-function.
The record does not assert RH, bounded responses, or temperedness. -/
structure RSData where
  L : ℂ → ℂ
  coeff : ℕ → ℝ
  conductor : ℝ
  conductor_pos : 0 < conductor
  gammaRank : ℕ
  gammaShift : Fin gammaRank → ℂ

/-- Completion correction for gamma_R factors and the regularized simple
poles at zero and one. The pole at one is represented by the finite
integral in rsResponse. -/
def rsCorrection (D : RSData) (s : ℂ) : ℂ :=
  s⁻¹ + (Real.log D.conductor : ℂ) / 2 +
    ∑ j : Fin D.gammaRank,
      (Complex.digamma ((s + D.gammaShift j) / 2) -
        (Real.log Real.pi : ℂ)) / 2

def rsPoint (X : ℕ) (t : ℝ) : ℂ := responsePoint X t

def rsPrimeSum (D : RSData) (X : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 2 X, (D.coeff n : ℂ) * (n : ℂ) ^ (-s)

/-- Same moving abscissa and simple-pole subtraction as the literal AHVRPNT
response. The two unused initial cutoffs are set to zero. -/
def rsResponse (D : RSData) (X : ℕ) (t : ℝ) : ℝ :=
  if 2 ≤ X then
    (rsCorrection D (rsPoint X t) +
      (∫ u in (1 : ℝ)..(X : ℝ), (u : ℂ) ^ (-rsPoint X t)) -
      rsPrimeSum D X (rsPoint X t)).re
  else 0

def rsStatistic (D : RSData) (X : ℕ) (f : TestFunction) : ℝ :=
  weightedStatistic (rsResponse D X) f

/-- A positive-length compact interval with a pole-free continuity
neighborhood for the completion correction on the moving strip.
The padding is not fixed, so intervals arbitrarily close to a pole
can be represented if a sufficiently small positive padding is available. -/
structure SafeInterval (D : RSData) where
  left : ℝ
  right : ℝ
  nondegenerate : left < right
  padding : ℝ
  padding_pos : 0 < padding
  correctionContinuous : ContinuousOn (rsCorrection D)
    {s : ℂ | (1 / 2 : ℝ) ≤ s.re ∧
      s.re ≤ (1 / 2 : ℝ) + width 2 ∧
      left - padding ≤ s.im ∧ s.im ≤ right + padding}

def intervalL1 {D : RSData} (I : SafeInterval D) (f : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Icc I.left I.right, |f t|

/-- Supremum finiteness written as one real uniform bound. -/
def RSLocalL1At (D : RSData) (I : SafeInterval D) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ X : ℕ, 2 ≤ X →
    intervalL1 I (rsResponse D X) ≤ B

structure RSFamily where
  Representation : Type
  datum : Representation → RSData
  Place : Representation → Type
  prime : (π : Representation) → Place π → ℕ
  prime_isPrime : ∀ π v, (prime π v).Prime
  satake : (π : Representation) → Place π → SatakeDatum
  residue_eq : ∀ π v, (satake π v).q = (prime π v : ℝ)

def RSLocalL1Bound (F : RSFamily) : Prop :=
  ∀ (π : F.Representation) (I : SafeInterval (F.datum π)),
    RSLocalL1At (F.datum π) I

/-- Frozen local project goal. No inhabitant is declared. -/
def AHVRPNT_RS_SPECIALISATION (F : RSFamily) : Prop :=
  AHVRPNT → RSLocalL1Bound F

def RAMANUJAN_1_4 (F : RSFamily) : Prop :=
  ∀ (π : F.Representation) (v : F.Place π)
    (j : Fin (F.satake π v).rank),
    ‖(F.satake π v).alpha j‖ ≤
      Real.exp (Real.log (F.satake π v).q / 4)

end RamanujansPackage
