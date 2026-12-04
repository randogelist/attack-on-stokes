import Spine.Bridges.DimensionalEnergyPath
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.EssSup

/-! # QFA / QFB weak dimensional generalisation

The cutoff is finite, not necessarily sharp, and is shared by every
Leray--Hopf witness from the original datum. The charge is the physical
critical Wiener norm, with values in ENNReal so a divergent Fourier sum
or integral is not interpreted as zero.

This is conditional assembly on the existing dimensional physical weak
equation. Weak existence, uniform finite-time admission, and the three
same-path small-Wiener restart clauses are separate hypotheses.
No transport of a solution by an abstract data-space isomorphism is used.
The whole-space Wiener formulation is restricted to d >= 3; the classical
planar case can be supplied separately.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.WeakQFDimensional

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators FourierTransform
open D3_QFB.EnergyPath

noncomputable section

/-- Componentwise real-to-complex embedding, in physical L² coordinates. -/
def complexify (d : ℕ) :
    Vec d →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi (fun i : Fin d =>
      Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin d => ℝ) i)))

/-- The actual L² Plancherel transform of the complexified real velocity. -/
def wholeFourier (d : ℕ) (a : Field (euclidean d)) :
    Lp (EuclideanSpace ℂ (Fin d)) 2 (volume : Measure (Vec d)) :=
  (Lp.fourierTransformₗᵢ (Vec d) (EuclideanSpace ℂ (Fin d)))
    ((complexify d).compLp a)

/-- Physical critical Wiener charge on Euclidean space.
The value assigned at xi=0 is immaterial in positive dimension. -/
def wholeWiener (d : ℕ) (a : Field (euclidean d)) : ℝ≥0∞ :=
  ∫⁻ ξ : Vec d, ENNReal.ofReal
    (‖wholeFourier d a ξ‖ / (2 * Real.pi * ‖ξ‖))

/-- The integer lattice coefficient with the very same product Haar
measure used by the native periodic energy path. -/
def torusFourier (d : ℕ) (a : Field (periodic d)) (k : Fin d → ℤ) :
    EuclideanSpace ℂ (Fin d) :=
  ∫ x, UnitAddTorus.mFourier (-k) x • complexify d (a x)
    ∂(periodic d).μ

def latticeVector (d : ℕ) (k : Fin d → ℤ) : Vec d :=
  WithLp.toLp 2 (fun i => (k i : ℝ))

/-- Mean-zero periodic critical Wiener charge, including every nonzero
lattice mode and retaining infinity when the series diverges. -/
def torusWiener (d : ℕ) (a : Field (periodic d)) : ℝ≥0∞ :=
  ∑' k : Fin d → ℤ, if k = 0 then 0 else
    ENNReal.ofReal (‖torusFourier d a k‖ /
      (2 * Real.pi * ‖latticeVector d k‖))

section Physical

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (M : Space d Ω)

/-- The native energy datum class: distributional incompressibility and
zero mean precisely when the chosen physical domain requires it. -/
def Admissible (a : Field M) : Prop :=
  weakDiv M (fun x => a x) ∧
  (M.zeroMean = true → (∫ x, a x ∂M.μ) = 0)

/-- Index the supremum by actual weak trajectories together with their
native physical gradient witnesses, not by freely chosen spectral paths. -/
abbrev LHPath (ν : ℝ) (a : Field M) :=
  Σ U : ℝ → Field M, Witness M ν a U

/-- The uniform finite-time admission operator. An empty path family has
supremum zero, so existence of a physical weak path is imposed separately. -/
def Q (W : Field M → ℝ≥0∞) (ν T : ℝ) (a : Field M) : ℝ≥0∞ :=
  ⨆ p : LHPath M ν a,
    essInf (fun t => W (p.1 t)) (volume.restrict (Ioo 0 T))

/-- First genuine restart time, with the original velocity and gradient.
The essential infimum permits intersecting with the full-measure set of
actual energy restart times. No minimizer of the infimum is required. -/
theorem exists_good_wiener_restart (W : Field M → ℝ≥0∞)
    {ν T : ℝ} {a : Field M} {θ : ℝ≥0∞}
    (small : Q M W ν T a < θ) (p : LHPath M ν a) :
    ∃ s ∈ Ioo (0 : ℝ) T, good M p.2 s ∧ W (p.1 s) < θ := by
  classical
  have hp : essInf (fun t => W (p.1 t)) (volume.restrict (Ioo 0 T)) < θ :=
    (le_iSup (fun q : LHPath M ν a =>
      essInf (fun t => W (q.1 t)) (volume.restrict (Ioo 0 T))) p).trans_lt small
  have hg : ∀ᵐ r ∂volume.restrict (Ioo 0 T), good M p.2 r :=
    (p.2.gradient.and p.2.laterEnergy).filter_mono
      (ae_mono (Measure.restrict_mono (fun _ h => h.1.le) le_rfl))
  by_contra hnone
  have low : ∀ᵐ r ∂volume.restrict (Ioo 0 T), θ ≤ W (p.1 r) := by
    filter_upwards [hg, ae_restrict_mem measurableSet_Ioo] with r hr hi
    exact le_of_not_gt (fun hlt => hnone ⟨r, hi, hr, hlt⟩)
  exact (not_lt_of_ge (le_essInf_of_ae_le θ low)) hp

/-- No modification of the original path is allowed in the energy identity. -/
def TailEnergy {ν : ℝ} {a : Field M}
    (p : LHPath M ν a) (δ : ℝ) : Prop :=
  ∀ t : ℝ, δ ≤ t →
    ‖p.1 t‖^2 + 2 * ν * (∫ r in Icc δ t, dissip M p.2.grad r) = ‖p.1 δ‖^2

/-- The original shifted velocity and gradient have native weak membership;
every competing global weak future from the exact trace agrees. -/
def UniqueFuture {ν : ℝ} {a : Field M}
    (p : LHPath M ν a) (δ : ℝ) : Prop :=
  (∃ h : Witness M ν (p.1 δ) (fun t => p.1 (δ + t)),
    h.grad = fun t => p.2.grad (δ + t)) ∧
  ∀ q : LHPath M ν (p.1 δ), ∀ t : ℝ, 0 ≤ t → q.1 t = p.1 (δ + t)

def WeakExistence (ν : ℝ) : Prop :=
  ∀ a : Field M, Admissible M a → Nonempty (LHPath M ν a)

/-- Universal finite-time admission is the open high-dimensional
analytical obligation, not a consequence of weak existence. -/
def FiniteAdmission (W : Field M → ℝ≥0∞) (c ν : ℝ) : Prop :=
  ∀ a : Field M, Admissible M a →
    ∃ T : ℝ, 0 < T ∧ Q M W ν T a < ENNReal.ofReal (c * ν)

/-- A clause required only at a genuinely admitted physical restart. -/
def RestartClause (W : Field M → ℝ≥0∞) (c ν : ℝ)
    (P : (a : Field M) → LHPath M ν a → ℝ → Prop) : Prop :=
  ∀ (a : Field M) (p : LHPath M ν a) (s : ℝ),
    0 < s → good M p.2 s → W (p.1 s) < ENNReal.ofReal (c * ν) →
    ∀ δ : ℝ, s < δ → P a p δ

/-- The three analytical restart providers, separated as in the
conditional native QFA3 restart theorem. -/
structure RestartInputs (W : Field M → ℝ≥0∞) (c ν : ℝ) : Prop where
  smooth : RestartClause M W c ν (fun _ p δ => smoothTail M ν p.1 δ)
  energy : RestartClause M W c ν (fun _ p δ => TailEnergy M p δ)
  future : RestartClause M W c ν (fun _ p δ => UniqueFuture M p δ)

/-- The common cutoff is outside the universal path quantifier.
Every later start has an actual smooth physical representative, the
energy identity, and a unique future from its own original trace. -/
def WeakConclusion (W : Field M → ℝ≥0∞) (c ν : ℝ) : Prop :=
  ∀ a : Field M, Admissible M a →
    Nonempty (LHPath M ν a) ∧
    ∃ T : ℝ, 0 < T ∧ Q M W ν T a < ENNReal.ofReal (c * ν) ∧
      ∀ (p : LHPath M ν a) (δ : ℝ), T < δ →
        smoothTail M ν p.1 δ ∧ TailEnergy M p δ ∧ UniqueFuture M p δ

/-- Same-path conditional closure on the actual physical model.
The single uniform admission time supplies a possibly different good
restart for each path. Its tail covers every strict later time. -/
theorem weakConclusion_of_admission (W : Field M → ℝ≥0∞) (c ν : ℝ)
    (existsPath : WeakExistence M ν)
    (admission : FiniteAdmission M W c ν)
    (restart : RestartInputs M W c ν) : WeakConclusion M W c ν := by
  intro a ha
  obtain ⟨T, hT, hQ⟩ := admission a ha
  refine ⟨existsPath a ha, T, hT, hQ, ?_⟩
  intro p δ hδ
  obtain ⟨s, hs, hg, hw⟩ := exists_good_wiener_restart M W hQ p
  have hsd := hs.2.trans hδ
  exact ⟨restart.smooth a p s hs.1 hg hw δ hsd,
    restart.energy a p s hs.1 hg hw δ hsd,
    restart.future a p s hs.1 hg hw δ hsd⟩

end Physical

/-- The periodic initial-data operator, at fixed dimension and viscosity. -/
def QFB_operator (d : ℕ) (ν T : ℝ) (a : Field (periodic d)) : ℝ≥0∞ :=
  Q (periodic d) (torusWiener d) ν T a

/-- The Euclidean initial-data operator using the full-volume transform. -/
def QFA_operator (d : ℕ) (ν T : ℝ) (a : Field (euclidean d)) : ℝ≥0∞ :=
  Q (euclidean d) (wholeWiener d) ν T a

/-- All finite periodic dimensions. A single positive constant is selected
per dimension, independently of viscosity, datum and trajectory. -/
theorem QFB_WEAK_DIMENSIONAL_GENERALISATION
    (c : ℕ → ℝ) (hc : ∀ d : ℕ, 2 ≤ d → 0 < c d)
    (existsPath : ∀ (d : ℕ), 2 ≤ d → ∀ ν : ℝ, 0 < ν →
      WeakExistence (periodic d) ν)
    (admission : ∀ (d : ℕ), 2 ≤ d → ∀ ν : ℝ, 0 < ν →
      FiniteAdmission (periodic d) (torusWiener d) (c d) ν)
    (restart : ∀ (d : ℕ), 2 ≤ d → ∀ ν : ℝ, 0 < ν →
      RestartInputs (periodic d) (torusWiener d) (c d) ν) :
    ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ ν : ℝ, 0 < ν →
      WeakConclusion (periodic d) (torusWiener d) C ν := by
  intro d hd
  refine ⟨c d, hc d hd, ?_⟩
  intro ν hν
  exact weakConclusion_of_admission (periodic d) (torusWiener d) (c d) ν
    (existsPath d hd ν hν) (admission d hd ν hν) (restart d hd ν hν)

/-- Euclidean counterpart of the same conditional architecture. Its
Wiener admission target starts at d=3, not at the infrared endpoint d=2. -/
theorem QFA_WEAK_DIMENSIONAL_GENERALISATION
    (c : ℕ → ℝ) (hc : ∀ d : ℕ, 3 ≤ d → 0 < c d)
    (existsPath : ∀ (d : ℕ), 3 ≤ d → ∀ ν : ℝ, 0 < ν →
      WeakExistence (euclidean d) ν)
    (admission : ∀ (d : ℕ), 3 ≤ d → ∀ ν : ℝ, 0 < ν →
      FiniteAdmission (euclidean d) (wholeWiener d) (c d) ν)
    (restart : ∀ (d : ℕ), 3 ≤ d → ∀ ν : ℝ, 0 < ν →
      RestartInputs (euclidean d) (wholeWiener d) (c d) ν) :
    ∀ d : ℕ, 3 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ ν : ℝ, 0 < ν →
      WeakConclusion (euclidean d) (wholeWiener d) C ν := by
  intro d hd
  refine ⟨c d, hc d hd, ?_⟩
  intro ν hν
  exact weakConclusion_of_admission (euclidean d) (wholeWiener d) (c d) ν
    (existsPath d hd ν hν) (admission d hd ν hν) (restart d hd ν hν)

#check @QFB_WEAK_DIMENSIONAL_GENERALISATION
#check @QFA_WEAK_DIMENSIONAL_GENERALISATION

end

end AttackOnStokes.Bridges.WeakQFDimensional
