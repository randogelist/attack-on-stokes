import MasterPackage.OnePointSectorGPRib
import MasterPackage.CoefficientExpansionBKQRHerglotzRib

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators

namespace MasterPackage.UniformApproximationEdges

/-!
SOURCE ONLY — UNCOMPILED.
A common approximation lemma repairs two unrelated edges without assuming their
desired conclusions: countable sharp test reconstruction, and local BKQR
profile reconstruction. Approximation is eventual in the cutoff and local
in the fixed evaluation parameter, not global over all complex samples.
-/

theorem tendsto_of_eventual_approximants
    {E : Type*} [MetricSpace E]
    (f : ℕ → E) (a : E) (approx : ℕ → ℕ → E) (target : ℕ → E)
    (hConv : ∀ j, Tendsto (approx j) atTop (𝓝 (target j)))
    (hApprox : ∀ ε : ℝ, 0 < ε →
      ∃ j R : ℕ, (∀ r : ℕ, R ≤ r → dist (f r) (approx j r) < ε) ∧
        dist (target j) a < ε) :
    Tendsto f atTop (𝓝 a) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨j, R, hf, ha⟩ := hApprox (ε / 3) (by linarith)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (hConv j))
    (ε / 3) (by linarith)
  refine ⟨max R K, ?_⟩
  intro r hr
  have hrR : R ≤ r := (le_max_left _ _).trans hr
  have hrK : K ≤ r := (le_max_right _ _).trans hr
  have h₁ := dist_triangle (f r) (approx j r) (target j)
  have h₂ := dist_triangle (f r) (target j) a
  linarith [hf r hrR, hK r hrK, ha]

open LanglandsAssembly
open AHVRPNTSharpCutoff

/-- Countable tests plus eventual simultaneous approximation of the two literal
statistics. The approximation field does not assume any reconstruction limit.
A dense family and local uniform operator bounds are a sufficient way to
construct it, but are not claimed here. -/
structure CountableSharpTestApproximation
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) where
  test : ℕ → TestFunction
  approximate : ∀ (f : TestFunction) (ε : ℝ), 0 < ε →
    ∃ j R : ℕ,
      (∀ X : ℕ, R ≤ X →
        dist (primeStatistic χ X f) (primeStatistic χ X (test j)) < ε) ∧
      dist (zeroStatistic χ (test j)) (zeroStatistic χ f) < ε

/-- Full sharp reconstruction is equivalent to convergence on countably
many tests under the explicit approximation estimate. -/
theorem SHARP_RECONSTRUCTION_IFF_COUNTABLE_TESTS
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (P : CountableSharpTestApproximation χ) :
    SharpReconstruction χ ↔
      ∀ j : ℕ, Tendsto (fun X : ℕ => primeStatistic χ X (P.test j))
        atTop (𝓝 (zeroStatistic χ (P.test j))) := by
  constructor
  · intro h j
    exact h (P.test j)
  · intro h f
    exact tendsto_of_eventual_approximants
      (fun X => primeStatistic χ X f) (zeroStatistic χ f)
      (fun j X => primeStatistic χ X (P.test j))
      (fun j => zeroStatistic χ (P.test j)) h (P.approximate f)

/-- A family of countable test laws yields the actual character-wise sharp
AHVRPNT challenger. No exact countable enumeration of all test statistics,
principal endpoint inhabitant, or reconstruction axiom is used. -/
theorem SHARP_AHVRPNT_OF_CHARACTERWISE_COUNTABLE_TESTS
    (P : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → CountableSharpTestApproximation χ)
    (h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (hp : χ.IsPrimitive) (j : ℕ),
      Tendsto (fun X : ℕ => primeStatistic χ X ((P q χ hp).test j))
        atTop (𝓝 (zeroStatistic χ ((P q χ hp).test j)))) :
    AHVRPNT_UNCONDITIONAL := by
  intro q _ χ hp
  exact (SHARP_RECONSTRUCTION_IFF_COUNTABLE_TESTS χ (P q χ hp)).mpr
    (h q χ hp)

open SectorIdentity FiveFormulations BKQRHerglotzSamplingRib
open FiniteBKQRHerglotzRib CoefficientExpansionBKQRHerglotzRib

/-- Fixed-z approximation by actual finite BKQR sums. One truncation works
for both target and all sufficiently late cutoff profiles. No uniformity in
z is asserted. -/
structure EventualLocalBKQRApproximation (B : BKQRData) (H : HerglotzData) where
  plusCoeff : ℂ → ℕ → ℂ
  minusCoeff : ℂ → ℕ → ℂ
  approximate : ∀ (sector : MasterSector) (z : ℂ) (ε : ℝ), 0 < ε →
    ∃ N R : ℕ,
      (∀ r : ℕ, R ≤ r →
        dist (H.profile sector r z)
          (coefficientProfileApprox B plusCoeff minusCoeff N sector r z) < ε) ∧
      dist (coefficientTargetApprox B plusCoeff minusCoeff N sector z)
        (H.targetProfile sector z) < ε

def truncationProfile (B : BKQRData) (H : HerglotzData)
    (P : EventualLocalBKQRApproximation B H) (N : ℕ) : HerglotzData where
  profile := coefficientProfileApprox B P.plusCoeff P.minusCoeff N
  targetProfile := coefficientTargetApprox B P.plusCoeff P.minusCoeff N

def truncationRepresentation (B : BKQRData) (H : HerglotzData)
    (P : EventualLocalBKQRApproximation B H) (N : ℕ) :
    FiniteBKQRHerglotzRepresentation B (truncationProfile B H P N) where
  support := fun _ => Finset.range N
  plusCoeff := P.plusCoeff
  minusCoeff := P.minusCoeff
  profile_eq := by intros; rfl
  target_eq := by intros; rfl

theorem BKQR_AT_TO_HERGLOTZ_AT_OF_EVENTUAL_LOCAL_APPROXIMATION
    (B : BKQRData) (H : HerglotzData)
    (P : EventualLocalBKQRApproximation B H)
    (sector : MasterSector) (h : BKQRAt B sector) :
    HerglotzAt H sector := by
  intro z
  apply tendsto_of_eventual_approximants
    (fun r => H.profile sector r z) (H.targetProfile sector z)
    (fun N r => coefficientProfileApprox B P.plusCoeff P.minusCoeff N sector r z)
    (fun N => coefficientTargetApprox B P.plusCoeff P.minusCoeff N sector z)
  · intro N
    exact BKQR_AT_TO_HERGLOTZ_AT_OF_FINITE_REPRESENTATION
      B (truncationProfile B H P N)
      (truncationRepresentation B H P N) sector h z
  · exact P.approximate sector z

/-- Repaired equivalence: local approximation supplies one direction and
exact sampling supplies the other. Existence of a physically meaningful
analytic realization is still a separate obligation. -/
theorem BKQR_IFF_HERGLOTZ_OF_EVENTUAL_LOCAL_APPROXIMATION
    (B : BKQRData) (H : HerglotzData)
    (I : BKQRHerglotzSamplingIdentification B H)
    (P : EventualLocalBKQRApproximation B H) :
    BKQRFormulation B ↔ HerglotzFormulation H := by
  constructor
  · intro h sector
    exact BKQR_AT_TO_HERGLOTZ_AT_OF_EVENTUAL_LOCAL_APPROXIMATION
      B H P sector (h sector)
  · exact HERGLOTZ_FORMULATION_TO_BKQR_FORMULATION_OF_SAMPLING B H I

#print axioms tendsto_of_eventual_approximants
#print axioms SHARP_RECONSTRUCTION_IFF_COUNTABLE_TESTS
#print axioms SHARP_AHVRPNT_OF_CHARACTERWISE_COUNTABLE_TESTS
#print axioms BKQR_IFF_HERGLOTZ_OF_EVENTUAL_LOCAL_APPROXIMATION

end MasterPackage.UniformApproximationEdges
