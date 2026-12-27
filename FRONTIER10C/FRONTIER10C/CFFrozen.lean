import FRONTIER10C.DMAllOrbits

namespace FRONTIER10C.DTA

noncomputable section

open Filter Topology

set_option autoImplicit false

/-! Frozen continued-fraction definitions. -/

abbrev CFCode := ℤ × (ℕ → ℕ)

abbrev CFLimit := CFCode ≃ {x : ℝ // Irrational x}

def CFSeed (t : Input) (τ : ℝ) : Prop :=
  τ ∈ Set.range (ev t) ∧
  τ ∈ Set.Ioo 0 1 ∧
  Irrational τ

def cfStage (a : CFCode) (τ : ℝ) (n : ℕ) : ℝ :=
  (a.1 : ℝ) +
    (List.range n).foldr
      (fun k u => ((a.2 k : ℝ) + 1 + u)⁻¹) τ

/-! T01 — Exact irrational generation and uniqueness. -/

def T01 (L : CFLimit) : Prop :=
  ∀ (t : Input) (τ : ℝ), CFSeed t τ →
    (∀ a : CFCode,
      Tendsto (cfStage a τ) atTop (𝓝 (L a).val)) ∧
    (∀ x : ℝ,
      Irrational x ↔
        ∃! a : CFCode,
          Tendsto (cfStage a τ) atTop (𝓝 x))

/-! T02 — Universal finite-stage transcendence. -/

def T02 : Prop :=
  ∀ (t : Input) (τ : ℝ), CFSeed t τ →
    ∀ (a : CFCode) (n : ℕ),
      cfStage a τ n ∈ Set.range (ev t) ∧
      Transcendental ℚ (cfStage a τ n)

/-! T03 — Differential algebraic independence. -/

def T03 : Prop :=
  ∀ (t : Input) (τ : ℝ), CFSeed t τ →
    ∀ (a : CFCode) (n : ℕ),
      AlgebraicIndependent
        (↥(algebraicClosure ℚ ℝ))
        (orbitAt t (cfStage a τ n))

/-! T04 — Universal seed independence. -/

def T04 : Prop :=
  ∀ (a : CFCode) (τ σ : ℝ),
    τ ∈ Set.Ioo 0 1 →
    σ ∈ Set.Ioo 0 1 →
    Tendsto
      (fun n => |cfStage a τ n - cfStage a σ n|)
      atTop (𝓝 0)

/-! T05 — Uniform Fibonacci convergence bound. -/

def T05 (L : CFLimit) : Prop :=
  ∀ (t : Input) (τ : ℝ), CFSeed t τ →
    ∀ (n : ℕ) (a : CFCode),
      |cfStage a τ n - (L a).val| ≤
        1 / (Nat.fib (n + 1) : ℝ) ^ 2

/-! Frozen master endpoint. -/

def T01_T05 : Prop :=
  ∃ L : CFLimit,
    T01 L ∧
    T02 ∧
    T03 ∧
    T04 ∧
    T05 L

end

end FRONTIER10C.DTA
