import AttackOnYM.NSEObstruction
import AttackOnYM.YMInterface
import Mathlib.Tactic.Ring

/-!
# GP event admission and the explicit NSE -> YM transport obligation

No physical transfer hypothesis is declared as a custom axiom. The
classical cutoff, scale identities, continuum observable admission,
normalized escape estimate and persistence are visible receiving
conditions. The scalar implication is separable from their proofs.
-/

set_option autoImplicit false

open MeasureTheory

namespace AttackOnYM

universe u v

variable {H : Type u} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]
  {Y : YMTransfer H} {X : Type v} [MeasurableSpace X]

noncomputable section

/-- Universal GP localizer. -/
def gpLocalizer (s : ℝ) : ℝ := (1 + 3 * s) / (1 + s)^3

/-- AX03 and B04 receiving interface. The physical observable must match
the classical gauge-invariant GP curvature observable, including its
continuum definition; measurability and range alone do not prove that match.
The scale relations are tied to the literal canonical action, not an
independent sequence. The event conditions are required on one tail. -/
structure GPEventAdmission {d : ObstructedDatum}
    (W : FouriermanWitness d) (M : YMMarkovInterface Y X) where
  startIndex : ℕ
  referenceScale : ℝ
  referenceScale_pos : 0 < referenceScale
  energyConstant_pos : 0 < inverseEnergyConstant d
  epsilon : ℕ → ℝ
  epsilon_pos : ∀ n : ℕ, 0 < epsilon n
  epsilon_small : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → epsilon n < δ
  scale : ℕ → ℝ
  scale_pos : ∀ n : ℕ, 0 < scale n
  scale_match : ∀ n : ℕ, startIndex ≤ n →
    scale n * (epsilon n)^2 = referenceScale
  action_match : ∀ n : ℕ, startIndex ≤ n →
    (epsilon n)^4 * canonicalAction d W.horizon n =
      inverseEnergyConstant d * referenceScale
  observable : ℕ → X → ℝ
  observable_measurable : ∀ n : ℕ, Measurable (observable n)
  observable_range : ∀ n : ℕ, ∀ x : X, 0 ≤ observable n x ∧ observable n x ≤ 1
  event : ℕ → Set X
  event_match : ∀ n : ℕ, event n = {x : X | 1 - epsilon n ≤ observable n x}
  event_measurable : ∀ n : ℕ, MeasurableSet (event n)
  event_pos : ∀ n : ℕ, startIndex ≤ n → 0 < M.eventMass (event n)
  event_half : ∀ n : ℕ, startIndex ≤ n → M.eventMass (event n) ≤ 1 / 2

namespace GPEventAdmission

variable {d : ObstructedDatum} {W : FouriermanWitness d}
  {M : YMMarkovInterface Y X}

/-- Actual equilibrium conditional first moment, read from the joint law.
No trajectory coupling is assumed in this definition. -/
def quantumDefect (A : GPEventAdmission W M) (n : ℕ) : ℝ :=
  (∫ z : X × X, (1 - A.observable n z.2)
    ∂(M.jointLaw.restrict (A.event n ×ˢ (Set.univ : Set X)))) /
    M.eventMass (A.event n)

def normalizedDefect (A : GPEventAdmission W M) (n : ℕ) : ℝ :=
  A.quantumDefect n / (A.epsilon n * (1 - M.eventMass (A.event n)))

/-- B05: explicit Markov escape bound receiving interface. It is the
elementary Markov inequality once the conditional measure is admitted. -/
def EscapeReadout (A : GPEventAdmission W M) : Prop :=
  ∀ n : ℕ, A.startIndex ≤ n →
    M.conductance (A.event n) ≤ A.normalizedDefect n

/-- O01: the unresolved dynamical GP persistence input. -/
def QuadraticPersistence (A : GPEventAdmission W M) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, A.startIndex ≤ n →
    A.quantumDefect n ≤ C * (A.epsilon n)^2

/-- Weaker sufficient physical persistence, with rare-event normalization. -/
def NormalizedPersistence (A : GPEventAdmission W M) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → A.normalizedDefect n < δ

/-- The quantitative quadratic persistence hypothesis implies normalized
persistence. The proof uses only the explicit scalar conditions. -/
theorem normalized_of_quadratic (A : GPEventAdmission W M)
    (hP : A.QuadraticPersistence) : A.NormalizedPersistence := by
  obtain ⟨C, hC, hbound⟩ := hP
  intro δ hδ
  have hden : 0 < 2 * C + 1 := by linarith
  obtain ⟨N, hN⟩ := A.epsilon_small (δ / (2 * C + 1)) (div_pos hδ hden)
  refine ⟨max N A.startIndex, ?_⟩
  intro n hn
  have hnN : N ≤ n := (le_max_left N A.startIndex).trans hn
  have hnA : A.startIndex ≤ n := (le_max_right N A.startIndex).trans hn
  have he := A.epsilon_pos n
  have hhalf := A.event_half n hnA
  have hp : 0 < 1 - M.eventMass (A.event n) := by linarith
  have hsmall : A.epsilon n * (2 * C + 1) < δ :=
    (lt_div_iff₀ hden).mp (hN n hnN)
  have hce : C * A.epsilon n < δ / 2 := by
    nlinarith only [hsmall, he]
  have hh : (1 / 2 : ℝ) ≤ 1 - M.eventMass (A.event n) := by linarith
  unfold normalizedDefect
  apply (div_lt_iff₀ (mul_pos he hp)).2
  calc
    A.quantumDefect n ≤ C * (A.epsilon n)^2 := hbound n hnA
    _ = (C * A.epsilon n) * A.epsilon n := by ring
    _ < (δ / 2) * A.epsilon n := mul_lt_mul_of_pos_right hce he
    _ = (δ * A.epsilon n) * (1 / 2) := by ring
    _ ≤ (δ * A.epsilon n) * (1 - M.eventMass (A.event n)) :=
      mul_le_mul_of_nonneg_left hh (mul_nonneg hδ.le he.le)
    _ = δ * (A.epsilon n * (1 - M.eventMass (A.event n))) := by ring

/-- B07 scalar receiving theorem; it does not use AX01. -/
theorem gap_collapse_of_normalized (A : GPEventAdmission W M)
    (hE : A.EscapeReadout) (hP : A.NormalizedPersistence) :
    Y.MassGapObstruction := by
  apply M.no_mass_gap_of_small_conductance
  intro δ hδ
  obtain ⟨N, hN⟩ := hP δ hδ
  let n := max N A.startIndex
  have hnN : N ≤ n := le_max_left _ _
  have hnA : A.startIndex ≤ n := le_max_right _ _
  have hp1 : M.eventMass (A.event n) < 1 := by
    have hh := A.event_half n hnA
    linarith
  exact ⟨A.event n, A.event_measurable n, A.event_pos n hnA, hp1,
    (hE n hnA).trans_lt (hN n hnN)⟩

theorem gap_collapse_of_quadratic (A : GPEventAdmission W M)
    (hE : A.EscapeReadout) (hP : A.QuadraticPersistence) :
    Y.MassGapObstruction :=
  A.gap_collapse_of_normalized hE (A.normalized_of_quadratic hP)

end GPEventAdmission

end
end AttackOnYM
