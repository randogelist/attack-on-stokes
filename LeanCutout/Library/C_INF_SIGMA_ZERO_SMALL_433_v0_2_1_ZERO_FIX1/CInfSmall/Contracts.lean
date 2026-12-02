import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Actual periodic smooth-small contracts

All physical quantities below are definitions on the normalized unit torus.
No existence, Sobolev, continuation, or uniqueness axiom is declared here.
The root is an actual PDE conclusion. The analytic endpoint proofs live in
separate modules and remain explicit hypotheses of the conditional assembly.

External native Lean 4.33.0 candidate. No local Lean execution.
-/

set_option autoImplicit false
set_option Elab.async true

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators ContDiff

noncomputable section
namespace CInfSmall

abbrev Torus := UnitAddTorus (Fin 3)
abbrev Vec := EuclideanSpace ℝ (Fin 3)
abbrev Field := Torus → Vec
abbrev ScalarField := Torus → ℝ
abbrev Velocity := ℝ → Field
abbrev Pressure := ℝ → ScalarField
abbrev Frequency := Fin 3 → ℤ
abbrev GradientField := Torus → Fin 3 → Fin 3 → ℝ

/-- Product of the probability Haar measures on the three unit circles. -/
def torusMeasure : Measure Torus :=
  Measure.pi (fun _ : Fin 3 =>
    (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))))

/-- The quotient map from Euclidean coordinates to the physical torus. -/
def quotientPoint (x : Vec) : Torus := fun i => (x i : AddCircle (1 : ℝ))

def liftField (f : Field) (x : Vec) : Vec := f (quotientPoint x)
def liftScalar (f : ScalarField) (x : Vec) : ℝ := f (quotientPoint x)

/-- Intrinsic coordinate translation; no representative of a quotient is chosen. -/
def coordinateShift (x : Torus) (j : Fin 3) (s : ℝ) : Torus :=
  Function.update x j (x j + (s : AddCircle (1 : ℝ)))

def spatialPartial (f : ScalarField) (j : Fin 3) (x : Torus) : ℝ :=
  deriv (fun s : ℝ => f (coordinateShift x j s)) 0

def divergence (f : Field) (x : Torus) : ℝ :=
  ∑ i : Fin 3, spatialPartial (fun y => f y i) i x

def jacobian (f : Field) : GradientField :=
  fun x j i => spatialPartial (fun y => f y i) j x

def spatialDerivative (j : Fin 3) (f : Field) (x : Torus) : Vec :=
  WithLp.toLp 2 (fun i : Fin 3 => spatialPartial (fun y => f y i) j x)

def laplacianComponent (f : Field) (i : Fin 3) (x : Torus) : ℝ :=
  ∑ j : Fin 3, spatialPartial (spatialPartial (fun y => f y i) j) j x

def convectionComponent (f : Field) (i : Fin 3) (x : Torus) : ℝ :=
  ∑ j : Fin 3, f x j * spatialPartial (fun y => f y i) j x

/-- At time zero this is the right derivative. -/
def timeDerivative (u : Velocity) (t : ℝ) (x : Torus) (i : Fin 3) : ℝ :=
  derivWithin (fun s : ℝ => u s x i) (Ici 0) t

def SmoothField (f : Field) : Prop := ContDiff ℝ ∞ (liftField f)
def SmoothScalar (f : ScalarField) : Prop := ContDiff ℝ ∞ (liftScalar f)
def MeanZero (f : Field) : Prop := (∫ x, f x ∂torusMeasure) = 0
def Solenoidal (f : Field) : Prop := ∀ x, divergence f x = 0

/-- Physical Fourier coefficient, using Mathlib's normalized unit-torus basis. -/
def fourierCoeff (f : Field) (k : Frequency) (i : Fin 3) : ℂ :=
  UnitAddTorus.mFourierCoeff (fun x : Torus => (f x i : ℂ)) k

def frequency (k : Frequency) : ℝ :=
  2 * Real.pi * Real.sqrt (∑ i : Fin 3, (k i : ℝ) ^ 2)

/-- The physical multiplier `Lambda = sqrt(-Delta)`, by Fourier synthesis.
Use on nonsmooth inputs requires a separate convergence theorem. -/
def lambdaField (f : Field) (x : Torus) : Vec :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    (∑' k : Frequency,
      (frequency k : ℂ) * fourierCoeff f k i * UnitAddTorus.mFourier k x).re)

def sobolevTerm (s : ℝ) (f : Field) (k : Frequency) : ℝ :=
  if k = 0 then 0
  else (frequency k) ^ (2 * s) * ∑ i : Fin 3, ‖fourierCoeff f k i‖ ^ 2

/-- Membership is separate from the totalized `tsum` norm. -/
def HasSobolevNorm (s : ℝ) (f : Field) : Prop :=
  MemLp f 2 torusMeasure ∧ Summable (sobolevTerm s f)

def hNorm (s : ℝ) (f : Field) : ℝ :=
  Real.sqrt (∑' k : Frequency, sobolevTerm s f k)

def criticalNorm (f : Field) : ℝ := hNorm (1 / 2 : ℝ) f
def dissipationNorm (f : Field) : ℝ := hNorm (3 / 2 : ℝ) f

theorem hNorm_nonneg (s : ℝ) (f : Field) : 0 ≤ hNorm s f :=
  Real.sqrt_nonneg _

theorem criticalNorm_nonneg (f : Field) : 0 ≤ criticalNorm f :=
  hNorm_nonneg _ _

theorem dissipationNorm_nonneg (f : Field) : 0 ≤ dissipationNorm f :=
  hNorm_nonneg _ _

def SmoothDatum (u0 : Field) : Prop :=
  SmoothField u0 ∧ MeanZero u0 ∧ Solenoidal u0

def SmallDatum (ν C3 : ℝ) (u0 : Field) : Prop :=
  SmoothDatum u0 ∧ criticalNorm u0 < ν / (8 * C3 ^ 3)

def NSEAt (ν : ℝ) (u : Velocity) (p : Pressure) (t : ℝ) : Prop :=
  ∀ x : Torus, ∀ i : Fin 3,
    timeDerivative u t x i + convectionComponent (u t) i x +
      spatialPartial (p t) i x = ν * laplacianComponent (u t) i x

/-- A local classical solution on the half-open interval `[0,T)`. -/
def ClassicalOn (ν : ℝ) (u0 : Field) (u : Velocity) (p : Pressure)
    (T : ℝ) : Prop :=
  0 < T ∧
  ContDiffOn ℝ ∞ (fun z : ℝ × Vec => u z.1 (quotientPoint z.2))
    ((Ico 0 T) ×ˢ (univ : Set Vec)) ∧
  ContDiffOn ℝ ∞ (fun z : ℝ × Vec => p z.1 (quotientPoint z.2))
    ((Ico 0 T) ×ˢ (univ : Set Vec)) ∧
  u 0 = u0 ∧
  (∀ t ∈ Ico 0 T, NSEAt ν u p t) ∧
  (∀ t ∈ Ico 0 T, Solenoidal (u t)) ∧
  (∀ t ∈ Ico 0 T, MeanZero (u t)) ∧
  (∀ t ∈ Ico 0 T, (∫ x, p t x ∂torusMeasure) = 0)

/-- Global classical evolution, expressed on every finite time slab.
Every point of `[0,∞)` lies strictly below some such endpoint; smoothness
through time zero, the physical equation, and pressure normalization are
therefore retained at every nonnegative time. -/
def GlobalEvolution (ν : ℝ) (u0 : Field) (u : Velocity) (p : Pressure) : Prop :=
  ∀ T : ℝ, 0 < T → ClassicalOn ν u0 u p T

/-- `C([0,∞);H^m)` for every natural `m`, including the strong initial trace. -/
def StrongSobolevTrace (u : Velocity) (u0 : Field) : Prop :=
  u 0 = u0 ∧
  (∀ m : ℕ, ∀ t ≥ 0, HasSobolevNorm (m : ℝ) (u t)) ∧
  (∀ m : ℕ, ∀ s ≥ 0,
    Tendsto (fun t : ℝ => hNorm (m : ℝ) (u t - u s))
      (nhdsWithin s (Ici 0)) (𝓝 0))

def kineticEnergy (f : Field) : ℝ := ∫ x, ‖f x‖ ^ 2 ∂torusMeasure

def gradientEnergy (J : GradientField) : ℝ :=
  ∫ x, (∑ j : Fin 3, ∑ i : Fin 3, (J x j i) ^ 2) ∂torusMeasure

def spatialLpNorm (q : ℝ) (f : Field) : ℝ :=
  (∫ x, ‖f x‖ ^ q ∂torusMeasure) ^ (1 / q)

def l6Norm (f : Field) : ℝ := spatialLpNorm 6 f

/-- The concrete Serrin `(4,6)` quantity. Finiteness includes integrability. -/
def Serrin46On (u : Velocity) (T : ℝ) : Prop :=
  (∀ᵐ t ∂(volume.restrict (Icc 0 T)), MemLp (u t) 6 torusMeasure) ∧
  IntegrableOn (fun t => (l6Norm (u t)) ^ 4) (Icc 0 T)

def WeakSolenoidal (f : Field) : Prop :=
  ∀ ψ : ScalarField, SmoothScalar ψ →
    (∫ x, (∑ i : Fin 3, f x i * spatialPartial ψ i x) ∂torusMeasure) = 0

def WeakGradient (f : Field) (J : GradientField) : Prop :=
  ∀ i j : Fin 3, ∀ ψ : ScalarField, SmoothScalar ψ →
    (∫ x, f x i * spatialPartial ψ j x ∂torusMeasure) =
      -(∫ x, J x j i * ψ x ∂torusMeasure)

def SmoothTest (φ : Velocity) : Prop :=
  ContDiff ℝ ∞ (fun z : ℝ × Vec => φ z.1 (quotientPoint z.2))

def WeakTest (T : ℝ) (φ : Velocity) : Prop :=
  SmoothTest φ ∧ (∀ t ∈ Icc 0 T, Solenoidal (φ t)) ∧ φ T = 0

def weakIntegrand (ν : ℝ) (U : Velocity)
    (J : ℝ → GradientField) (φ : Velocity) (t : ℝ) (x : Torus) : ℝ :=
  (∑ i : Fin 3, U t x i * deriv (fun s : ℝ => φ s x i) t) +
  (∑ j : Fin 3, ∑ i : Fin 3,
    U t x j * U t x i * spatialPartial (fun y => φ t y i) j x) -
  ν * (∑ j : Fin 3, ∑ i : Fin 3,
    J t x j i * spatialPartial (fun y => φ t y i) j x)

def WeakEquation (ν : ℝ) (u0 : Field) (T : ℝ) (U : Velocity)
    (J : ℝ → GradientField) : Prop :=
  ∀ φ : Velocity, WeakTest T φ →
    (∫ t in Icc 0 T, ∫ x, weakIntegrand ν U J φ t x ∂torusMeasure) +
      (∫ x, inner ℝ (u0 x) (φ 0 x) ∂torusMeasure) = 0

/-- Concrete finite-horizon periodic Leray--Hopf class.

`J` is a weak spatial gradient. The definition includes the distributional
equation, weak L² continuity, strong initial trace, finite dissipation, and
the energy inequality from zero and almost every later start time.
No regularity, Serrin bound, or smallness is imposed on the competitor.
-/
def LerayHopf (ν : ℝ) (u0 : Field) (T : ℝ) (U : Velocity) : Prop :=
  ∃ J : ℝ → GradientField,
    AEStronglyMeasurable (fun z : ℝ × Torus => U z.1 z.2)
      ((volume.restrict (Icc 0 T)).prod torusMeasure) ∧
    (∀ i j : Fin 3,
      AEStronglyMeasurable (fun z : ℝ × Torus => J z.1 z.2 j i)
        ((volume.restrict (Icc 0 T)).prod torusMeasure)) ∧
    (∀ t ∈ Icc 0 T, MemLp (U t) 2 torusMeasure) ∧
    (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      (∀ i j : Fin 3, MemLp (fun x => J t x j i) 2 torusMeasure) ∧
        WeakGradient (U t) (J t)) ∧
    IntegrableOn (fun t => gradientEnergy (J t)) (Icc 0 T) ∧
    (∀ v : Field, MemLp v 2 torusMeasure →
      ContinuousOn (fun t => ∫ x, inner ℝ (U t x) (v x) ∂torusMeasure)
        (Icc 0 T)) ∧
    (∀ t ∈ Icc 0 T, WeakSolenoidal (U t)) ∧
    (U 0 =ᵐ[torusMeasure] u0) ∧
    Tendsto (fun t => Real.sqrt (kineticEnergy (U t - u0)))
      (nhdsWithin 0 (Icc 0 T)) (𝓝 0) ∧
    WeakEquation ν u0 T U J ∧
    (∀ t ∈ Icc 0 T,
      kineticEnergy (U t) + 2 * ν *
        (∫ s in Icc 0 t, gradientEnergy (J s)) ≤ kineticEnergy u0) ∧
    (∀ᵐ s ∂(volume.restrict (Icc 0 T)), ∀ t ∈ Icc s T,
      kineticEnergy (U t) + 2 * ν *
        (∫ r in Icc s t, gradientEnergy (J r)) ≤ kineticEnergy (U s))

def LHUnique (ν : ℝ) (u0 : Field) (u : Velocity) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ U : Velocity, LerayHopf ν u0 T U →
    ∀ t ∈ Icc 0 T, U t =ᵐ[torusMeasure] u t

def GlobalConclusion (ν : ℝ) (u0 : Field) : Prop :=
  ∃ u : Velocity, ∃ p : Pressure,
    GlobalEvolution ν u0 u p ∧ StrongSobolevTrace u u0 ∧ LHUnique ν u0 u

def FrozenRoot (C3 : ℝ) : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u0 : Field, SmallDatum ν C3 u0 → GlobalConclusion ν u0

end CInfSmall
end
