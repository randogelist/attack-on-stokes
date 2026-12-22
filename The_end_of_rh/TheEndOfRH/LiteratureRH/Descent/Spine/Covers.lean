import TheEndOfRH.LiteratureRH.main
import RiemannHypothesis.FromDirichlet
import ArtinRH.FromFiniteHecke
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH.Descent

open LanglandsAssembly

/-- All providers refer to the SAME already fixed universal family U. -/
structure DedekindCover (U : UniversalCompletedLFamily) : Prop where
  existsContinuation : ∀ (K : Type) [Field K] [NumberField K],
    Nonempty (DedekindContinuation K)
  zeroCover : ∀ (K : Type) [Field K] [NumberField K]
      (f : DedekindContinuation K) (s : ℂ),
    InCriticalStrip s → f.value s = 0 →
    ∃ M : U.Object, U.nontrivialZero M s

structure StripCover (U : UniversalCompletedLFamily) (F : StripLFamily) : Prop where
  inhabited : Nonempty F.Object
  cover : ZeroCover F.marked U

/-- Arithmetic weight w is shifted to unitary coordinate s - w/2. -/
structure CompletedCover (U : UniversalCompletedLFamily) (F : CompletedFamily) : Prop where
  inhabited : Nonempty F.Object
  cover : ∀ L s, F.regular L s → F.value L s = 0 →
    ∃ M : U.Object, U.nontrivialZero M (s - ((F.weight L / 2 : ℝ) : ℂ))

structure UnitaryCover (U : UniversalCompletedLFamily) (F : CompletedFamily) : Prop where
  completed : CompletedCover U F
  weight_zero : ∀ L, F.weight L = 0

structure EllipticCover (U : UniversalCompletedLFamily) : Prop where
  existsCompletion : ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∃ L Λ : ℂ → ℂ, IsEllipticCompletion E L Λ
  cover : ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∀ L Λ : ℂ → ℂ, IsEllipticCompletion E L Λ →
    ∀ s : ℂ, Λ s = 0 →
    ∃ M : U.Object, U.nontrivialZero M (s - ((1 / 2 : ℝ) : ℂ))

/-- A separate analytic obligation: URH alone does not remove poles.
A candidate totalized continuation must agree with the Euler function.
All its bad points must be covered, and points on the line must be regular.
These are not consequences asserted by this file. -/
structure ArtinRegularitySupply (U : UniversalCompletedLFamily)
    (A : ArtinHolomorphyData) where
  value : A.Object → ℂ → ℂ
  nontrivial : ∃ L, A.irreducibleNontrivial L
  agreement : ∀ L, A.irreducibleNontrivial L → ∀ s : ℂ,
    1 < s.re → value L s = A.eulerValue L s
  offStripRegular : ∀ L, A.irreducibleNontrivial L → ∀ s : ℂ,
    ¬ InCriticalStrip s → DifferentiableAt ℂ (value L) s
  badPointCover : ∀ L, A.irreducibleNontrivial L → ∀ s : ℂ,
    InCriticalStrip s → ¬ DifferentiableAt ℂ (value L) s →
    ∃ M : U.Object, U.nontrivialZero M s
  lineRegular : ∀ L, A.irreducibleNontrivial L → ∀ s : ℂ,
    s.re = (1 : ℝ) / 2 → DifferentiableAt ℂ (value L) s

/-- Hypothetical independent geometric-to-analytic spectral realization.
Not inferred from number-field URH or from the Weil endpoint itself. -/
structure WeilSpectralCover (U : UniversalCompletedLFamily)
    (F : WeilFamily) : Prop where
  inhabited : Nonempty F.Object
  cover : ∀ L, ∃ M : U.Object, ∃ z : ℂ,
    U.nontrivialZero M z ∧
    ‖F.eigenvalue L‖ =
      Real.rpow (F.q L : ℝ) (((F.degree L : ℝ) - 1) / 2 + z.re)

theorem coveredCompleted_zeroLine {U : UniversalCompletedLFamily}
    {F : CompletedFamily} (C : CompletedCover U F)
    (hu : UNIVERSAL_RH U) : F.ZeroLine := by
  refine ⟨C.inhabited, ?_⟩
  intro L s hr hz
  obtain ⟨M, hM⟩ := C.cover L s hr hz
  have h := hu M (s - ((F.weight L / 2 : ℝ) : ℂ)) hM
  simp only [Complex.sub_re, Complex.ofReal_re] at h
  linarith

theorem coveredCompleted_unitary {U : UniversalCompletedLFamily}
    {F : CompletedFamily} (C : UnitaryCover U F)
    (hu : UNIVERSAL_RH U) : F.UnitaryRH := by
  refine ⟨C.completed.inhabited, C.weight_zero, ?_⟩
  intro L s hr hz
  have h := (coveredCompleted_zeroLine C.completed hu).2 L s hr hz
  rw [C.weight_zero L] at h
  linarith

end TheEndOfRH.LiteratureRH.Descent
