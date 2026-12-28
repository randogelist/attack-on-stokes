import LogMass

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

noncomputable section

namespace ConditionalClosure

open Filter Topology

def naturalFrequency (p : ℕ → Prop) (X : ℕ) : ℝ :=
  (DensityCounts.count p X : ℝ) / (X : ℝ)

def UpperDensityAtMost (p : ℕ → Prop) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ,
    X₀ ≤ X → 0 < X → naturalFrequency p X ≤ b + ε

def NaturalDensityZero (p : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ,
    X₀ ≤ X → 0 < X → naturalFrequency p X < ε

def geometricBudget (j : ℕ) : ℝ := (608 / 6561 : ℝ) * (6561 / 8192 : ℝ) ^ j

/-- The exact residue estimate, supplied by GeometricRefinement.lean.
This controls representatives only; it is not a bound on their saturation. -/
def GeometricRefinementBound : Prop :=
  ∀ j : ℕ, 1 ≤ j → UpperDensityAtMost (D j) (geometricBudget j)

theorem geometric_budget_tends_zero : Tendsto geometricBudget atTop (𝓝 0) := by
  change Tendsto (fun j : ℕ => (608 / 6561 : ℝ) * (6561 / 8192 : ℝ) ^ j) atTop (𝓝 0)
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 6561 / 8192 by norm_num)
    (show (6561 / 8192 : ℝ) < 1 by norm_num)
  simpa only [mul_zero] using h.const_mul (608 / 6561 : ℝ)

theorem natural_frequency_mono {p q : ℕ → Prop}
    (hpq : ∀ n, p n → q n) (X : ℕ) : naturalFrequency p X ≤ naturalFrequency q X := by
  have hn := DensityCounts.count_mono (p := p) (q := q) (X := X) (Y := X)
    (Nat.le_refl X) (fun n _ hn => hpq n hn)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) (Nat.cast_nonneg X)

theorem geometric_refinement_implies_null_limit (geometric : GeometricRefinementBound) :
    NaturalDensityZero DInf := by
  intro ε hε
  have he : ∀ᶠ j in atTop, geometricBudget j < ε / 2 :=
    (tendsto_order.mp geometric_budget_tends_zero).2 (ε / 2) (by linarith)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp he
  let j := max j₀ 1
  have hj1 : 1 ≤ j := le_max_right _ _
  have hj : geometricBudget j < ε / 2 := hj₀ j (le_max_left _ _)
  obtain ⟨X₀, hX₀⟩ := geometric j hj1 (ε / 2) (by linarith)
  refine ⟨X₀, ?_⟩
  intro X hX hpos
  have hmono := natural_frequency_mono (fun n (hn : DInf n) => hn j) X
  have hbound := hX₀ X hX hpos
  linarith

end ConditionalClosure
