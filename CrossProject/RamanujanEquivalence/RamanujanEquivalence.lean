import Mathlib

/-!
# Fixed-prime Ramanujan equivalence endpoint

This is the first Lean target of the top-down program. It identifies the
fixed-prime Ramanujan exponent-zero statement with subexponential cumulative
Kuznetsov energy, assuming the registered two-sided Kuznetsov growth law.
-/

namespace AttackOnRamanujan

/-- A sequence is subexponential at the natural-number scale when every
positive exponential envelope eventually dominates it. -/
def EventuallySubexponential (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
      a K ≤ Real.exp (ε * (K : ℝ))

/-- The fixed-prime Ramanujan conclusion in exponent form. -/
def FixedPrimeRamanujan (θ : ℝ) : Prop := θ = 0

/-- Lower half of the cumulative Kuznetsov exponent law. -/
def HasKuznetsovLowerRate (p : ℕ) (θ : ℝ)
    (targetEnergy : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
      Real.exp ((4 * θ * Real.log (p : ℝ) - δ) * (K : ℝ)) ≤
        targetEnergy K

/-- Upper half of the cumulative Kuznetsov exponent law. -/
def HasKuznetsovUpperRate (p : ℕ) (θ : ℝ)
    (targetEnergy : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
      targetEnergy K ≤
        Real.exp ((4 * θ * Real.log (p : ℝ) + δ) * (K : ℝ))

/-- The exact two-sided bridge between the local Satake exponent and the
cumulative Kuznetsov energy. -/
structure KuznetsovExponentBridge (p : ℕ) (θ : ℝ)
    (targetEnergy : ℕ → ℝ) : Prop where
  lowerRate : HasKuznetsovLowerRate p θ targetEnergy
  upperRate : HasKuznetsovUpperRate p θ targetEnergy

/-- The arithmetic statement paired with fixed-prime Ramanujan. -/
def KuznetsovEnergySubexponential (targetEnergy : ℕ → ℝ) : Prop :=
  EventuallySubexponential targetEnergy

/-- First equivalence endpoint: under the exact two-sided Kuznetsov growth
law, fixed-prime Ramanujan is equivalent to subexponential cumulative
Kuznetsov energy. -/
theorem RAMANUJAN_IFF_KUZNETSOV_ENERGY_SUBEXPONENTIAL
    {p : ℕ} {θ : ℝ} {targetEnergy : ℕ → ℝ}
    (hp : 1 < p)
    (hθ : 0 ≤ θ)
    (bridge : KuznetsovExponentBridge p θ targetEnergy) :
    FixedPrimeRamanujan θ ↔
      KuznetsovEnergySubexponential targetEnergy := by
  constructor
  · intro hRamanujan
    change θ = 0 at hRamanujan
    subst θ
    unfold KuznetsovEnergySubexponential EventuallySubexponential
    intro ε hε
    obtain ⟨N, hN⟩ := bridge.upperRate ε hε
    refine ⟨N, ?_⟩
    intro K hNK
    simpa using hN K hNK
  · intro hSubexponential
    change θ = 0
    by_contra hθ0
    have hθpos : 0 < θ := lt_of_le_of_ne hθ (Ne.symm hθ0)
    have hpReal : (1 : ℝ) < (p : ℝ) := by
      exact_mod_cast hp
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hpReal
    have hRate : 0 < 4 * θ * Real.log (p : ℝ) := by
      positivity
    let quarter : ℝ := (4 * θ * Real.log (p : ℝ)) / 4
    have hquarter : 0 < quarter := by
      dsimp [quarter]
      positivity
    obtain ⟨N₁, hN₁⟩ := bridge.lowerRate quarter hquarter
    have hSub : EventuallySubexponential targetEnergy := hSubexponential
    obtain ⟨N₂, hN₂⟩ := hSub quarter hquarter
    let K : ℕ := max N₁ N₂ + 1
    have hN₁K : N₁ ≤ K := by
      dsimp [K]
      omega
    have hN₂K : N₂ ≤ K := by
      dsimp [K]
      omega
    have hKposNat : 0 < K := by
      dsimp [K]
      omega
    have hKpos : 0 < (K : ℝ) := by
      exact_mod_cast hKposNat
    have hChain :
        Real.exp ((4 * θ * Real.log (p : ℝ) - quarter) * (K : ℝ)) ≤
          Real.exp (quarter * (K : ℝ)) :=
      le_trans (hN₁ K hN₁K) (hN₂ K hN₂K)
    have hQuarterLess :
        quarter < 4 * θ * Real.log (p : ℝ) - quarter := by
      dsimp [quarter]
      nlinarith
    have hExponent :
        quarter * (K : ℝ) <
          (4 * θ * Real.log (p : ℝ) - quarter) * (K : ℝ) :=
      mul_lt_mul_of_pos_right hQuarterLess hKpos
    have hStrict :
        Real.exp (quarter * (K : ℝ)) <
          Real.exp ((4 * θ * Real.log (p : ℝ) - quarter) * (K : ℝ)) :=
      Real.exp_lt_exp.mpr hExponent
    exact (not_lt_of_ge hChain) hStrict

end AttackOnRamanujan
