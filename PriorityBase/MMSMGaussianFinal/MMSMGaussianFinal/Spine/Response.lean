import GGHGaussianEmporer.main
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
The response is computed from a given set and the same law at every angle.
No free choice of the rotation statistic is part of the final statement.
-/

noncomputable section
open MeasureTheory GGHGaussianEmporer
open scoped Classical
set_option autoImplicit false

namespace MMSMGaussianFinal

universe u

abbrev Triple (E : Type u) := E × E × E
abbrev Six (E : Type u) := Triple E × Triple E

variable {E : Type u} [MeasurableSpace E]

def threeLaw (μ : Measure E) : Measure (Triple E) :=
  μ.prod (μ.prod μ)

def sixLaw (μ : Measure E) : Measure (Six E) :=
  (threeLaw μ).prod (threeLaw μ)

variable [AddCommGroup E] [Module ℝ E]

/-- Three successes and a failure of the (2,2,-1)/3 mixture. -/
def failure (D : Set E) : Set (Triple E) :=
  {z | z.1 ∈ D ∧ z.2.1 ∈ D ∧ z.2.2 ∈ D ∧
    GGHGaussianEmporer.Algebra.mix z.1 z.2.1 z.2.2 ∉ D}

def delta (μ : Measure E) (D : Set E) : ℝ :=
  (threeLaw μ).real (failure D)

/-- The path for k > 0 has endpoints x and y. Only 0 ≤ j ≤ k is used.
The endpoint clauses avoid a trigonometric normalization obligation. -/
def rotate (k j : ℕ) (x y : E) : E :=
  if j = 0 then x else if j = k then y else
    let θ := (j : ℝ) * Real.pi / (2 * (k : ℝ))
    Real.cos θ • x + Real.sin θ • y

def corner (D : Set E) (k j : ℕ) (z : Six E) (a b : Bool) : ℤ :=
  if ((if a then z.2.1 else z.1.1),
      (if b then z.2.2.1 else z.1.2.1),
      rotate k j z.1.2.2 z.2.2.2) ∈ failure D then 1 else 0

def path (D : Set E) (k j : ℕ) (z : Six E) : ℤ :=
  Rotation.rect (corner D k j z)

/-- The argument order in cost is the later then the earlier endpoint. -/
def stepCost (D : Set E) (k j : ℕ) : Six E → ℝ :=
  Rotation.cost (path D k) (j + 1) j

def response (μ : Measure E) (D : Set E) (k : ℕ) : ℝ :=
  ∫ z, stepCost D k 0 z ∂(sixLaw μ)

def interaction (μ : Measure E) (D : Set E) : ℝ :=
  response μ D 1 / 8

theorem response_nonneg (μ : Measure E) (D : Set E) (k : ℕ) :
    0 ≤ response μ D k := by
  unfold response
  apply integral_nonneg
  intro z
  unfold stepCost Rotation.cost
  exact sq_nonneg _

theorem corner_binary (D : Set E) (k j : ℕ) (z : Six E) (a b : Bool) :
    corner D k j z a b = 0 ∨ corner D k j z a b = 1 := by
  unfold corner
  by_cases h : ((if a then z.2.1 else z.1.1),
      (if b then z.2.2.1 else z.1.2.1),
      rotate k j z.1.2.2 z.2.2.2) ∈ failure D
  · exact Or.inr (if_pos h)
  · exact Or.inl (if_neg h)

/-- All complete rotations have the same endpoints, pointwise. -/
theorem end_cost (D : Set E) (k : ℕ) (hk : 0 < k) :
    Rotation.cost (path D k) k 0 = stepCost D 1 0 := by
  have hlast : path D k k = path D 1 1 := by
    funext z
    unfold path
    apply congrArg Rotation.rect
    funext a b
    simp [corner, rotate, hk.ne']
  have hfirst : path D k 0 = path D 1 0 := by
    funext z
    unfold path
    apply congrArg Rotation.rect
    funext a b
    simp [corner, rotate]
  funext z
  change ((path D k k z : ℝ) - (path D k 0 z : ℝ)) ^ 2 =
    ((path D 1 1 z : ℝ) - (path D 1 0 z : ℝ)) ^ 2
  rw [hlast, hfirst]

/-- These inputs concern the specified product measure, event and path.
Neither full coverage nor asymptotic rotation decay is a field. -/
structure Inputs (μ : Measure E) (D : Set E) : Prop where
  event_meas : MeasurableSet D
  failure_meas : MeasurableSet (failure D)
  mass : Mass (μ.real Dᶜ) (delta μ D) (interaction μ D) (response μ D)
  integrable : ∀ k : ℕ, 0 < k → ∀ j < k, Integrable (stepCost D k j) (sixLaw μ)
  stationary : ∀ k : ℕ, 0 < k → ∀ j < k,
    (∫ z, stepCost D k j z ∂(sixLaw μ)) = response μ D k

/-- The two step hypotheses used for the telescope, independent of Mass. -/
structure Steps (μ : Measure E) (D : Set E) : Prop where
  integrable : ∀ k : ℕ, 0 < k → ∀ j < k, Integrable (stepCost D k j) (sixLaw μ)
  stationary : ∀ k : ℕ, 0 < k → ∀ j < k,
    (∫ z, stepCost D k j z ∂(sixLaw μ)) = response μ D k

/-- Construct the rotation record of the previously checked package. -/
def Steps.law {μ : Measure E} {D : Set E} (h : Steps μ D) :
    Rotation.Law (sixLaw μ) (interaction μ D) (response μ D) where
  corners := corner D
  binary := corner_binary D
  end_int := by
    intro k hk
    change Integrable (Rotation.cost (path D k) k 0) (sixLaw μ)
    rw [end_cost D k hk]
    exact h.integrable 1 (by decide) 0 (by decide)
  step_int := h.integrable
  end_eq := by
    intro k hk
    change (∫ z, Rotation.cost (path D k) k 0 z ∂(sixLaw μ)) = 8 * interaction μ D
    rw [end_cost D k hk]
    change response μ D 1 = 8 * (response μ D 1 / 8)
    ring
  step_eq := h.stationary

def Inputs.law {μ : Measure E} {D : Set E} (h : Inputs μ D) :
    Rotation.Law (sixLaw μ) (interaction μ D) (response μ D) :=
  Steps.law (μ := μ) (D := D) ⟨h.integrable, h.stationary⟩

/-- The integer telescope alone transfers a small-angle subsequence to
complete resampling. No comparison to the missing probability is used. -/
theorem Steps.complete_zero {μ : Measure E} {D : Set E} (h : Steps μ D)
    (hs : SmallRotation (response μ D)) : response μ D 1 = 0 := by
  refine le_antisymm ?_ (response_nonneg μ D 1)
  by_contra ht
  have hp : 0 < response μ D 1 := lt_of_not_ge ht
  have hi : 0 < 2 * interaction μ D := by
    unfold interaction
    positivity
  obtain ⟨k, _, hk, hv⟩ := hs (2 * interaction μ D) hi 1
  exact (not_lt_of_ge (Rotation.bound h.law k hk)) hv

/-- An alternative test needs only complete resampling. Its estimates are
about the single eight-corner square, with no stationarity hypothesis. -/
structure ResamplingBounds (μ : Measure E) (D : Set E) : Prop where
  event_meas : MeasurableSet D
  failure_meas : MeasurableSet (failure D)
  integrable : Integrable (stepCost D 1 0) (sixLaw μ)
  upper : interaction μ D ≤ μ.real Dᶜ
  lower : ∃ C : ℝ, 0 < C ∧ (μ.real Dᶜ) ^ 4 ≤ C * interaction μ D

theorem Inputs.bounds {μ : Measure E} {D : Set E} (h : Inputs μ D) :
    ResamplingBounds μ D where
  event_meas := h.event_meas
  failure_meas := h.failure_meas
  integrable := h.integrable 1 (by decide) 0 (by decide)
  upper := h.mass.contraction.trans h.mass.subset
  lower := h.mass.quartic

theorem ResamplingBounds.zero_iff {μ : Measure E} {D : Set E}
    (h : ResamplingBounds μ D) : μ.real Dᶜ = 0 ↔ response μ D 1 = 0 := by
  constructor
  · intro hb
    have hu := h.upper
    unfold interaction at hu
    rw [hb] at hu
    exact le_antisymm (by linarith) (response_nonneg μ D 1)
  · intro hv
    obtain ⟨C, _, hl⟩ := h.lower
    unfold interaction at hl
    rw [hv, zero_div, mul_zero] at hl
    exact le_antisymm (le_of_not_gt (fun hp => (not_lt_of_ge hl) (pow_pos hp 4)))
      measureReal_nonneg

end MMSMGaussianFinal
end
