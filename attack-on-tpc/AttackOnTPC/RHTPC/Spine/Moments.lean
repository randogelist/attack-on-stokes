import AttackOnTPC.RHTPC.Spine.AnalyticInputs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Localized Mellin moments

The center a=(t+1)² and frequency τ are fixed before the cutoff varies.
One of three consecutive logarithmic orders and a phase can depend on X.
The common factorial cancels between the moment and the norm.
-/

set_option autoImplicit false
noncomputable section

open Filter

namespace AttackOnTPC.RHTPC

def momentOrder (t X : ℕ) : ℕ := ⌊(t : ℝ)^2 * Real.log X⌋₊

def momentWeight (t m n : ℕ) : ℝ :=
  (Real.log n)^m / (n : ℝ)^((t+1)^2 + 2)

def momentSquare (t m X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 X, (momentWeight t m n)^2

def phaseFactor (τ φ : ℝ) (n : ℕ) : ℝ :=
  (1 - Real.cos (τ * Real.log n - φ)) / 2

def signedMoment (t m X : ℕ) (τ φ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 X, momentWeight t m n * (phaseFactor τ φ n * (-logSignal n))

/-- The outstanding analytic estimate uses a specific log-power family.
The test function cannot be chosen freely from the negative samples. -/
def LocalizedMoments : Prop :=
  ¬ _root_.RiemannHypothesis →
    ∃ (δ : ℝ) (t : ℕ) (τ : ℝ), 0 < δ ∧ 1 ≤ t ∧
      ∀ᶠ X : ℕ in atTop, ∃ (m : ℕ) (φ : ℝ),
        m ≤ momentOrder t X ∧ momentOrder t X ≤ m+2 ∧
          Real.sqrt (momentSquare t m X * (X : ℝ)^((4 : ℝ) + δ)) ≤ signedMoment t m X τ φ

theorem momentSquare_pos (t m X : ℕ) (hX : 2 ≤ X) : 0 < momentSquare t m X := by
  unfold momentSquare
  refine Finset.sum_pos ?_ ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hX⟩⟩
  intro n hn
  have hn2 := (Finset.mem_Icc.mp hn).1
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hl := Real.log_pos hn1
  have hp := zero_lt_one.trans hn1
  unfold momentWeight
  exact pow_pos (div_pos (pow_pos hl _) (pow_pos hp _)) _

theorem signedMoment_upper (t m X : ℕ) (τ φ : ℝ) :
    signedMoment t m X τ φ ≤
      ∑ n ∈ Finset.Icc 2 X, momentWeight t m n * max 0 (-logSignal n) := by
  unfold signedMoment
  refine Finset.sum_le_sum fun n hn => ?_
  have hn2 := (Finset.mem_Icc.mp hn).1
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
  have hw : 0 ≤ momentWeight t m n :=
    div_nonneg (pow_nonneg hl _) (pow_nonneg (Nat.cast_nonneg n) _)
  have h0 : 0 ≤ phaseFactor τ φ n := by
    unfold phaseFactor
    linarith only [Real.cos_le_one (τ * Real.log n - φ)]
  have h1 : phaseFactor τ φ n ≤ 1 := by
    unfold phaseFactor
    linarith only [Real.neg_one_le_cos (τ * Real.log n - φ)]
  refine mul_le_mul_of_nonneg_left ?_ hw
  exact (mul_le_mul_of_nonneg_left (le_max_right 0 (-logSignal n)) h0).trans
    (mul_le_of_le_one_left (le_max_left _ _) h1)

theorem energy_of_moment (t m X : ℕ) (τ φ y : ℝ) (hX : 2 ≤ X) (hy : 0 ≤ y)
    (h : Real.sqrt (momentSquare t m X * y) ≤ signedMoment t m X τ φ) :
    y ≤ logEnergy X := by
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h.trans (signedMoment_upper t m X τ φ)) 2
  have hv := momentSquare_pos t m X hX
  rw [Real.sq_sqrt (mul_nonneg hv.le hy)] at hs
  refine le_of_mul_le_mul_left ?_ hv
  exact hs.trans (Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 2 X)
    (momentWeight t m) (fun n => max 0 (-logSignal n)))

theorem growth_of_localized (h : LocalizedMoments) : MellinGrowth := by
  intro hf
  obtain ⟨δ, t, τ, hd, _, hw⟩ := h hf
  refine ⟨δ, hd, ?_⟩
  filter_upwards [hw, eventually_ge_atTop (2 : ℕ)] with X hx h2
  obtain ⟨m, φ, _, _, hm⟩ := hx
  exact energy_of_moment t m X τ φ _ h2 (Real.rpow_nonneg (Nat.cast_nonneg X) _) hm

end AttackOnTPC.RHTPC
