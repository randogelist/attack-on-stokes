import FrontierArchive.Profile.FrontierTarget

set_option autoImplicit false

/-!
# Two-scale transport into actual Frontier A

`ActualFrontier` asks for one common cutoff at which *every* restart-failure
layer below `K N` is small.  Separate cofinal estimates do not synchronize
(see `SEPARATE_COFINAL_ZERO_DOES_NOT_GIVE_COMMON_SMALLNESS`).

This file isolates a sufficient arithmetic mechanism which really does
synchronize the layers:

1. every fixed finite restart depth is eventually small at all sufficiently
   large cutoffs; and
2. the deep restart layers admit one uniform geometric envelope `C * rho^k`
   with `0 <= rho < 1`.

The theorem below proves, with no Collatz or Mazur premise, that these two
properties imply the *actual* `layerMax` Frontier A predicate.

The two transport properties are not asserted here.  They are the precise
remaining arithmetic targets for the heavy-prefix / weighted-restart side.
-/

noncomputable section
open Filter
open scoped Topology BigOperators

namespace CollatzFrontierTransport

open CollatzActualProfile

/-- Each fixed failure depth tends to zero strongly enough that after one
cutoff it stays small at every later cutoff.  This is stronger than merely
having separate cofinal good cutoffs, and therefore can be synchronized over
a finite set of depths. -/
def FixedLayerEventuallySmall : Prop :=
  ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → layerMass N k < ε

/-- A common geometric majorant for all actual failure layers at all relevant
cutoffs.  The crucial arithmetic content is `rho < 1`. -/
def UniformGeometricLayerEnvelope (C ρ : ℝ) : Prop :=
  ∀ N k : ℕ, k < K N → layerMass N k ≤ C * ρ ^ k

/-- Equivalent tail-style interface extracted from a geometric envelope. -/
def UniformDeepLayerSmall : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ k₀ : ℕ, ∀ N k : ℕ, k₀ ≤ k → k < K N → layerMass N k < ε

/-- Finitely many eventual fixed-depth estimates can be synchronized at one
single cutoff threshold. -/
theorem FINITE_LOW_LAYERS_EVENTUALLY_SMALL
    (hFixed : FixedLayerEventuallySmall) :
    ∀ L : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ k : ℕ, k < L → layerMass N k < ε := by
  intro L
  induction L with
  | zero =>
      intro ε hε
      refine ⟨0, ?_⟩
      intro N hN k hk
      omega
  | succ L ih =>
      intro ε hε
      rcases ih ε hε with ⟨N₁, hN₁⟩
      rcases hFixed L ε hε with ⟨N₂, hN₂⟩
      refine ⟨max N₁ N₂, ?_⟩
      intro N hN k hk
      by_cases hEq : k = L
      · subst k
        exact hN₂ N ((le_max_right N₁ N₂).trans hN)
      · exact hN₁ N ((le_max_left N₁ N₂).trans hN) k (by omega)

/-- A genuinely subcritical geometric layer envelope gives one uniform small
bound for every sufficiently deep actual restart layer. -/
theorem GEOMETRIC_ENVELOPE_GIVES_UNIFORM_DEEP_SMALLNESS
    (C ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hEnv : UniformGeometricLayerEnvelope C ρ) :
    UniformDeepLayerSmall := by
  intro ε hε
  have hPow : Tendsto (fun k : ℕ => ρ ^ k) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  have hLim : Tendsto (fun k : ℕ => C * ρ ^ k) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using hPow.const_mul C
  have hEventually : ∀ᶠ k : ℕ in atTop, C * ρ ^ k < ε :=
    (tendsto_order.1 hLim).2 ε hε
  rcases eventually_atTop.1 hEventually with ⟨k₀, hk₀⟩
  refine ⟨k₀, ?_⟩
  intro N k hk hkK
  exact lt_of_le_of_lt (hEnv N k hkK) (hk₀ k hk)

/-- The exact low-depth/high-depth synchronization theorem.  This theorem lands
on `CollatzActualProfile.ActualFrontier`, not on a surrogate frontier. -/
theorem LOW_HIGH_TRANSPORT_IMPLIES_ACTUAL_FRONTIER
    (hFixed : FixedLayerEventuallySmall)
    (hDeep : UniformDeepLayerSmall) :
    ActualFrontier := by
  intro ε hε Nstart
  have hhalf : 0 < ε / 2 := by linarith
  rcases hDeep (ε / 2) hhalf with ⟨L, hDeepL⟩
  rcases FINITE_LOW_LAYERS_EVENTUALLY_SMALL hFixed L (ε / 2) hhalf with
    ⟨Nlow, hLow⟩
  let N : ℕ := max Nstart Nlow
  have hNstart : Nstart ≤ N := by
    dsimp [N]
    exact le_max_left _ _
  have hNlow : Nlow ≤ N := by
    dsimp [N]
    exact le_max_right _ _
  refine ⟨N, hNstart, ?_⟩
  have hMax : layerMax N ≤ ε / 2 := by
    apply (LAYER_MAX_LE_IFF N (ε / 2)).2
    constructor
    · exact le_of_lt hhalf
    · intro k hkK
      apply le_of_lt
      by_cases hkL : k < L
      · exact hLow N hNlow k hkL
      · exact hDeepL N k (by omega) hkK
  linarith

/-- One compact certificate for the current arithmetic target. -/
structure GeometricFrontierTransportCertificate where
  C : ℝ
  ρ : ℝ
  rho_nonneg : 0 ≤ ρ
  rho_lt_one : ρ < 1
  fixed : FixedLayerEventuallySmall
  envelope : UniformGeometricLayerEnvelope C ρ

/-- A checked geometric transport certificate is an unconditional proof of
actual Frontier A. -/
theorem GEOMETRIC_TRANSPORT_CERTIFICATE_IMPLIES_ACTUAL_FRONTIER
    (cert : GeometricFrontierTransportCertificate) : ActualFrontier := by
  apply LOW_HIGH_TRANSPORT_IMPLIES_ACTUAL_FRONTIER cert.fixed
  exact GEOMETRIC_ENVELOPE_GIVES_UNIFORM_DEEP_SMALLNESS
    cert.C cert.ρ cert.rho_nonneg cert.rho_lt_one cert.envelope

end CollatzFrontierTransport
