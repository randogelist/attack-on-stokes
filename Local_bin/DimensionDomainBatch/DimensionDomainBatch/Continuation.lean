import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace DimensionDomainBatch.Continuation

/-- Sobolev order for data at the Navier–Stokes scaling. -/
noncomputable def dataOrder (d : ℕ) : ℝ := (d : ℝ) / 2 - 1

/-- Sobolev order in the time-fourth-power trajectory budget. -/
noncomputable def trajectoryOrder (d : ℕ) : ℝ := ((d : ℝ) - 1) / 2

theorem trajectoryOrder_eq (d : ℕ) : trajectoryOrder d = dataOrder d + 1 / 2 := by
  unfold trajectoryOrder dataOrder
  ring

/-- This is exactly the range where the critical data order lies between energy
and a single derivative. It includes the order-zero and order-one endpoints. -/
theorem oneGradientRange (d : ℕ) :
    (0 ≤ dataOrder d ∧ dataOrder d ≤ 1) ↔ (2 ≤ d ∧ d ≤ 4) := by
  unfold dataOrder
  constructor
  · intro ⟨hl, hu⟩
    constructor
    · exact_mod_cast (show (2 : ℝ) ≤ d by linarith)
    · exact_mod_cast (show (d : ℝ) ≤ 4 by linarith)
  · intro ⟨hl, hu⟩
    have a : (2 : ℝ) ≤ d := by exact_mod_cast hl
    have b : (d : ℝ) ≤ 4 := by exact_mod_cast hu
    constructor <;> linarith

/-- Per-mode mass at a positive integer frequency, with derivative order m. -/
def modeMass (m k : ℕ) (amplitude : ℝ) : ℝ := (k : ℝ) ^ (2 * m) * amplitude ^ 2

/-- The squared critical Sobolev weight on one mode is k^(d−2) for d ≥ 2. -/
def criticalModeMass (d k : ℕ) (amplitude : ℝ) : ℝ := (k : ℝ) ^ (d - 2) * amplitude ^ 2

/-- In every d ≥ 5, a transverse Fourier coefficient of amplitude 1/k
has bounded mass at orders zero and one and unbounded critical mass. -/
theorem highDimensionalModeObstruction (d : ℕ) (hd : 5 ≤ d) (bound : ℝ) :
    ∃ k : ℕ, 0 < k ∧ modeMass 0 k ((k : ℝ)⁻¹) ≤ 1 ∧
      modeMass 1 k ((k : ℝ)⁻¹) = 1 ∧ bound < criticalModeMass d k ((k : ℝ)⁻¹) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max bound 1)
  have hOne : (1 : ℝ) < k := lt_of_le_of_lt (le_max_right _ _) hk
  have hB : bound < k := lt_of_le_of_lt (le_max_left _ _) hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hn : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  refine ⟨k, by exact_mod_cast hkpos, ?_, ?_, ?_⟩
  · simp only [modeMass, mul_zero, pow_zero, one_mul]
    rw [inv_pow]
    exact inv_le_one_of_one_le₀ (by nlinarith : 1 ≤ (k : ℝ)^2)
  · norm_num [modeMass, inv_pow, hn]
  · have expo : d - 2 = (d - 5 + 1) + 2 := by omega
    have hMass : criticalModeMass d k ((k : ℝ)⁻¹) = (k : ℝ)^(d-5) * k := by
      unfold criticalModeMass
      rw [expo, pow_add, pow_succ, inv_pow]
      field_simp
    rw [hMass]
    exact hB.trans_le (le_mul_of_one_le_left hkpos.le (one_le_pow₀ hOne.le))

/-- Unit-three-torus QFB waiting time as a function of squared L² norm. -/
noncomputable def cutoff (energy viscosity : ℝ) : ℝ :=
  energy ^ 2 / (8 * Real.pi ^ 2 * viscosity ^ 5)

/-- For side length L the unit pullback v(s,y)=L u(L²s,Ly) has squared L²
norm energy/L using physical volume in dimension three. Scaling time back
cancels the two factors of L in the cutoff. -/
theorem cubeCutoff (length energy viscosity : ℝ) (hL : 0 < length) :
    length ^ 2 * cutoff (energy / length) viscosity = cutoff energy viscosity := by
  unfold cutoff
  field_simp [ne_of_gt hL]

end DimensionDomainBatch.Continuation
