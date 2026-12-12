import OddZeta.Uniform10r3.Spine.PairSeries
import OddZeta.Uniform10r3.Spine.ChordBound

/-! Regularized logarithmic Vandermonde bound for complex perturbations. -/
noncomputable section
namespace UniformOddZeta.Fourier
open Real
variable {ι : Type*} [DecidableEq ι]

def logPairs (s : Finset ι) (z : ι → ℂ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s.erase i, Real.log ‖z i - z j‖

def radialError (K ρ : ℝ) : ℝ :=
  -K * (K-1) * log (4*ρ) + K^2 * log 4 -
    2*K * log (1-ρ) + 8*(1-ρ)*K^2

theorem log_pairs_le (s : Finset ι) (θ : ι → ℝ) (z : ι → ℂ) (ρ : ℝ)
    (h0 : 0 < ρ) (h1 : ρ < 1)
    (hne : ∀ i ∈ s, ∀ j ∈ s.erase i, z i ≠ z j)
    (he : ∀ i ∈ s, ∀ j ∈ s.erase i,
      4 * ρ * (‖z i - (↑((1 + cos (θ i)) / 2 : ℝ) : ℂ)‖ +
        ‖z j - (↑((1 + cos (θ j)) / 2 : ℝ) : ℂ)‖) ≤ (1 - ρ)^2) :
    logPairs s z + chordEnergy s θ ρ ≤
      -(s.card:ℝ) * ((s.card:ℝ)-1) * log (4*ρ) := by
  unfold logPairs chordEnergy
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _i ∈ s, ((s.card:ℝ)-1) * (-log (4*ρ)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← Finset.sum_add_distrib]
      calc
        _ ≤ ∑ _j ∈ s.erase i, -log (4*ρ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          linarith only [chord_bound ρ (θ i) (θ j) (z i) (z j) h0 h1
            (he i hi j hj) (hne i hi j hj)]
        _ = _ := by
          have hc : 1 ≤ s.card := Finset.card_pos.mpr ⟨i, hi⟩
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi,
            Nat.cast_sub hc, Nat.cast_one]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem weighted_radial_bound (s : Finset ι) (θ : ι → ℝ) (z : ι → ℂ)
    (a b c d C N ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1)
    (hne : ∀ i ∈ s, ∀ j ∈ s.erase i, z i ≠ z j)
    (he : ∀ i ∈ s, ∀ j ∈ s.erase i,
      4 * ρ * (‖z i - (↑((1 + cos (θ i)) / 2 : ℝ) : ℂ)‖ +
        ‖z j - (↑((1 + cos (θ j)) / 2 : ℝ) : ℂ)‖) ≤ (1 - ρ)^2) :
    logPairs s z + N * (∑ i ∈ s, poly a b c d ((1 + cos (θ i)) / 2)) ≤
      -(s.card:ℝ)^2 * log 4 + N^2 * energy a b c d C +
        N * ((s.card:ℝ) - C*N) * coeff0 a b c d + radialError s.card ρ := by
  apply finite_weight_bound
  unfold radialError
  linear_combination log_pairs_le s θ z ρ h0 h1 hne he +
    chordEnergy_lower s θ ρ h0.le h1

end UniformOddZeta.Fourier
