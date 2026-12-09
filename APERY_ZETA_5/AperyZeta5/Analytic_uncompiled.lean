import AperyZeta5.Coefficients_uncompiled
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! AZ04. Explicit contour and Stirling contracts; conditional decay assembly. -/

namespace AperyZeta5

noncomputable section

def gamma : ℝ := 6 * Real.log 3 - 4 * Real.log 2

def contourEnvelope (n : ℕ) : ℝ :=
  Real.pi ^ 4 * ((n : ℝ) + 1 / 2) / 8 *
    (extendedKernel n ((n : ℂ) + 1 / 2)).re

def ContourEstimate : Prop :=
  ∀ n : ℕ, 0 < n → |seriesValue n| ≤ contourEnvelope n

def StirlingEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    contourEnvelope n ≤ Real.exp (-(gamma - ε) * (n : ℝ))

def Decay : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |raw n| ≤ Real.exp (-(gamma - ε) * (n : ℝ))

structure AnalyticProviders : Prop where
  identification : SeriesIdentification
  contour : ContourEstimate
  stirling : StirlingEstimate

theorem decay_of_estimates (H : AnalyticProviders) : Decay := by
  intro ε hε
  obtain ⟨N, hN⟩ := H.stirling ε hε
  refine ⟨max N 1, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  rw [H.identification n]
  exact (H.contour n (by omega)).trans (hN n (le_trans (le_max_left N 1) hn))

end

end AperyZeta5
