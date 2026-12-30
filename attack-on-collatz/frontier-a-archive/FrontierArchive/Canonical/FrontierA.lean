import FrontierArchive.ThreeFile.Collatz
import FrontierArchive.ThreeFile.DirectBasinClosure

set_option autoImplicit false

/-!
# Frontier A: our construction

This is the public mathematics file.  It exposes the actual restart-layer
observable, the fixed-target predecessor-density interface, and the five-step
reduction from a hypothetical Collatz counterexample to an eventual positive
floor for the Frontier-A layer maximum.

The implementation lemmas live under `Internal/`; this file is the complete
public theorem surface for that machinery.
-/

noncomputable section
open Filter

namespace CollatzFrontierA

open CollatzProblem
open CollatzHypothesisDischarge
open CollatzActualProfile
open CollatzDirectBasin

/-- The actual Frontier-A statement. -/
abbrev FrontierA : Prop := ActualFrontier

/-- Fixed-target predecessor-density statement supplied by the Mazur input. -/
abbrev MazurPredecessorDensity : Prop := ActualPredecessorDensity

/-! ## Canonical constructed Frontier object

The Frontier observable is data first, proposition second.  The object below
is constructed directly from the actual ordinary-Collatz restart profile; its
definition has no `Collatz`, `FrontierA`, density, or regularity hypothesis.
-/

/-- The three pieces of data exposed by the Frontier construction. -/
structure FrontierConstruction where
  cutoff : ℕ → ℕ
  layerMass : ℕ → ℕ → ℝ
  layerMax : ℕ → ℝ

/-- The canonical Frontier construction extracted from the actual restart
partition of ordinary Collatz dynamics.  This is an unconditional definition. -/
def canonicalFrontier : FrontierConstruction where
  cutoff := CollatzActualProfile.K
  layerMass := CollatzActualProfile.layerMass
  layerMax := CollatzActualProfile.layerMax

/-- Cofinal smallness is a property of any constructed Frontier object. -/
def FrontierRegularity (F : FrontierConstruction) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ,
    ∃ N : ℕ, N₀ ≤ N ∧ F.layerMax N < ε

/-- The actual constructed Frontier-A proposition. -/
def ConstructedFrontierA : Prop :=
  FrontierRegularity canonicalFrontier

@[simp] theorem CANONICAL_FRONTIER_CUTOFF (N : ℕ) :
    canonicalFrontier.cutoff N = CollatzActualProfile.K N := rfl

@[simp] theorem CANONICAL_FRONTIER_LAYER_MASS (N k : ℕ) :
    canonicalFrontier.layerMass N k = CollatzActualProfile.layerMass N k := rfl

@[simp] theorem CANONICAL_FRONTIER_LAYER_MAX (N : ℕ) :
    canonicalFrontier.layerMax N = CollatzActualProfile.layerMax N := rfl

/-- The named constructed property is definitionally the original Frontier-A
statement; there is no additional mathematical assumption hidden here. -/
theorem CONSTRUCTED_FRONTIER_A_IFF_FRONTIER_A :
    ConstructedFrontierA ↔ FrontierA := by
  rfl

/-- Failure of ordinary Collatz produces an eligible bad target. -/
theorem STEP1_COUNTEREXAMPLE_GIVES_ELIGIBLE_BAD_TARGET
    (hNot : ¬ CollatzProblem.Collatz) :
    ∃ c : ℕ, Bad c ∧ c % 3 ≠ 0 := by
  rcases NOT_COLLATZ_HAS_BAD hNot with ⟨n, hn⟩
  exact BAD_HAS_ELIGIBLE_TARGET n hn

/-- Mazur's fixed-target statement gives positive lower density for the basin. -/
theorem STEP2_MAZUR_GIVES_POSITIVE_PREDECESSOR_DENSITY
    (hMazur : MazurPredecessorDensity)
    {c : ℕ} (hc : Bad c) (hc3 : c % 3 ≠ 0) :
    DaggerMazur.PosLowerDensity (Predecessor c) :=
  hMazur c hc.1 hc3

/-- Positive lower natural density gives eventual positive harmonic basin mass. -/
theorem STEP3_DENSITY_GIVES_POSITIVE_BASIN_MASS
    {c : ℕ}
    (hDensity : DaggerMazur.PosLowerDensity (Predecessor c)) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → η ≤ basinMass c N :=
  BASIN_POSITIVE_HARMONIC_GAP hDensity

/-- Direct square-root restart geometry bounds the same basin by terminal layers. -/
theorem STEP4_DIRECT_BASIN_UPPER_BOUND
    {c : ℕ} (hc : Bad c)
    (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M) :
    basinMass c N ≤
      (M : ℝ) * layerMax N +
      basinCoefficient c * (1 / 2 : ℝ) ^ M +
      1 / DaggerMazur.H (N + 1) :=
  DIRECT_BASIN_TERMINAL_BOUND hc N M hN hM

/-- Hence a counterexample plus Mazur forces an eventual positive Frontier floor. -/
theorem STEP5_COUNTEREXAMPLE_FORCES_EVENTUAL_LAYER_FLOOR
    (hMazur : MazurPredecessorDensity)
    (hNot : ¬ CollatzProblem.Collatz) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → δ < layerMax N :=
  COUNTEREXAMPLE_FORCES_EVENTUAL_LAYER_FLOOR hMazur hNot



/-! ## Hard/cofinal formulation of Frontier A

The purpose of this section is to turn `FrontierA` into a concrete arithmetic
construction target.  A successful proof does not need to estimate every
cutoff.  For every requested dyadic accuracy it is enough to produce one
arbitrarily late cutoff at which *all* active layers are simultaneously small.
-/

open CollatzBrutalChain

/-- At one cutoff `N`, every active actual failure layer is at most `2^{-q}`. -/
def DyadicLayerGoal (q N : ℕ) : Prop :=
  ∀ k : ℕ, k < K N → layerMass N k ≤ (1 / 2 : ℝ) ^ q

/-- The hard arithmetic version of Frontier A: arbitrarily late simultaneous
smallness of all active layers, at every dyadic precision. -/
def HardFrontier : Prop :=
  ∀ q N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ DyadicLayerGoal q N

/-- The exact eventual-floor obstruction to Frontier A. -/
def EventualPositiveLayerFloor : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → δ ≤ layerMax N

/-- The simultaneous layer goal is exactly a bound on `layerMax`. -/
theorem DYADIC_GOAL_IFF_MAX_BOUND (q N : ℕ) :
    DyadicLayerGoal q N ↔ layerMax N ≤ (1 / 2 : ℝ) ^ q := by
  constructor
  · intro h
    exact (LAYER_MAX_LE_IFF N _).2 ⟨pow_nonneg (by norm_num) _, h⟩
  · intro h k _hk
    exact (LAYER_LE_MAX N k).trans h

/-- Frontier A is equivalent to the countable dyadic target. -/
theorem FRONTIER_A_IFF_HARD_FRONTIER : FrontierA ↔ HardFrontier := by
  constructor
  · intro hFrontier q N₀
    have hPos : 0 < (1 / 2 : ℝ) ^ q := pow_pos (by norm_num) _
    rcases hFrontier ((1 / 2 : ℝ) ^ q) hPos N₀ with ⟨N, hN, hSmall⟩
    exact ⟨N, hN, (DYADIC_GOAL_IFF_MAX_BOUND q N).2 (le_of_lt hSmall)⟩
  · intro hTarget ε hε N₀
    rcases GEOMETRIC_SELECTOR_AFTER 1 (1 / 2) (by norm_num) (by norm_num)
        ε hε 0 with ⟨q, _hq, hqSmall⟩
    have hPow : (1 / 2 : ℝ) ^ q < ε := by
      simpa only [one_mul] using hqSmall
    rcases hTarget q N₀ with ⟨N, hN, hGoal⟩
    exact ⟨N, hN,
      lt_of_le_of_lt ((DYADIC_GOAL_IFF_MAX_BOUND q N).1 hGoal) hPow⟩

/-- Frontier A says exactly that no positive eventual floor exists. -/
theorem FRONTIER_A_IFF_NO_POSITIVE_FLOOR :
    FrontierA ↔ ¬ EventualPositiveLayerFloor := by
  classical
  constructor
  · intro hFrontier hFloor
    rcases hFloor with ⟨δ, hδ, N₀, hN₀⟩
    rcases hFrontier δ hδ N₀ with ⟨N, hN, hSmall⟩
    exact (not_lt_of_ge (hN₀ N hN)) hSmall
  · intro hNoFloor ε hε N₀
    by_contra hNone
    apply hNoFloor
    refine ⟨ε, hε, N₀, ?_⟩
    intro N hN
    apply le_of_not_gt
    intro hSmall
    exact hNone ⟨N, hN, hSmall⟩

/-! ## Constructive majorant target

A future arithmetic/combinatorial proof can supply an explicit majorant `U`.
The two obligations are deliberately separated: prove `U` dominates every
actual layer, then prove `U` is simultaneously small along a cofinal sequence.
-/

/-- `U` dominates every active actual layer. -/
def ActualLayerMajorant (U : ℕ → ℕ → ℝ) : Prop :=
  ∀ N k : ℕ, k < K N → layerMass N k ≤ U N k

/-- At every dyadic precision, `U` is simultaneously small on all active layers
at some arbitrarily late cutoff. -/
def CofinalDyadicMajorant (U : ℕ → ℕ → ℝ) : Prop :=
  ∀ q N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
    ∀ k : ℕ, k < K N → U N k ≤ (1 / 2 : ℝ) ^ q

/-- A single explicit object carrying exactly the two obligations needed to
prove Frontier A. -/
structure FrontierMajorantCertificate where
  U : ℕ → ℕ → ℝ
  sound : ActualLayerMajorant U
  cofinalSmall : CofinalDyadicMajorant U

/-- Any sound cofinally-small layer majorant discharges Frontier A. -/
theorem SOUND_MAJORANT_DISCHARGES_FRONTIER (U : ℕ → ℕ → ℝ)
    (hSound : ActualLayerMajorant U) (hSmall : CofinalDyadicMajorant U) :
    FrontierA := by
  apply FRONTIER_A_IFF_HARD_FRONTIER.2
  intro q N₀
  rcases hSmall q N₀ with ⟨N, hN, hBound⟩
  refine ⟨N, hN, ?_⟩
  intro k hk
  exact (hSound N k hk).trans (hBound k hk)

/-- The concrete constructor interface for the remaining Frontier-A problem. -/
theorem FRONTIER_MAJORANT_CERTIFICATE_IMPLIES_FRONTIER_A
    (C : FrontierMajorantCertificate) : FrontierA :=
  SOUND_MAJORANT_DISCHARGES_FRONTIER C.U C.sound C.cofinalSmall

/-- Conversely, Frontier A itself canonically yields a certificate: use the
actual layer mass as its own exact majorant.  Thus the certificate notion is
neither weaker nor stronger than Frontier A. -/
def frontierMajorantCertificateOfFrontierA
    (hFrontier : FrontierA) : FrontierMajorantCertificate where
  U := fun N k => layerMass N k
  sound := by
    intro N k _hk
    exact le_rfl
  cofinalSmall := by
    intro q N₀
    rcases FRONTIER_A_IFF_HARD_FRONTIER.mp hFrontier q N₀ with
      ⟨N, hN, hGoal⟩
    exact ⟨N, hN, hGoal⟩

/-- Exact logical characterization of the constructive target. -/
theorem FRONTIER_A_IFF_EXISTS_MAJORANT_CERTIFICATE :
    FrontierA ↔ Nonempty FrontierMajorantCertificate := by
  constructor
  · intro hFrontier
    exact ⟨frontierMajorantCertificateOfFrontierA hFrontier⟩
  · intro hCert
    rcases hCert with ⟨C⟩
    exact FRONTIER_MAJORANT_CERTIFICATE_IMPLIES_FRONTIER_A C

end CollatzFrontierA
