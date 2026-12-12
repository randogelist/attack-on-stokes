import OddZeta.Uniform10r3.Spine.ChordSeries

/-! Sum the actual pair series, retaining all diagonal contributions. -/
noncomputable section
namespace UniformOddZeta.Fourier
open Real Filter Topology
variable {ι : Type*} [DecidableEq ι]

def chordEnergy (s : Finset ι) (θ : ι → ℝ) (ρ : ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s.erase i,
    (-log (diskChord ρ (θ i + θ j)) + -log (diskChord ρ (θ i - θ j)))

def pairMode (s : Finset ι) (θ : ι → ℝ) (ρ : ℝ) (n : ℕ) :=
  radialWeight ρ n * pairSum s (fun i => (n:ℝ)*θ i)

theorem chordEnergy_series (s : Finset ι) (θ : ι → ℝ) (ρ : ℝ)
    (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    HasSum (pairMode s θ ρ) (chordEnergy s θ ρ) := by
  unfold chordEnergy pairMode pairSum
  simp only [Finset.mul_sum, mul_add]
  refine hasSum_sum fun i _ => hasSum_sum fun j _ => ?_
  simpa only [mul_add, mul_sub] using
    (chord_series ρ (θ i + θ j) h0 h1).add (chord_series ρ (θ i - θ j) h0 h1)

private theorem after_four (f : ℕ → ℝ) (g : ℝ) (h : HasSum f g) :
    HasSum (fun n => f (n+5)) (g - ∑ i ∈ Finset.range 5, f i) := by
  rw [hasSum_nat_add_iff 5, sub_add_cancel]
  exact h

theorem chordEnergy_lower (s : Finset ι) (θ : ι → ℝ) (ρ : ℝ)
    (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    penalty (∑ i ∈ s, cos (θ i)) (∑ i ∈ s, cos (2 * θ i))
      (∑ i ∈ s, cos (3 * θ i)) (∑ i ∈ s, cos (4 * θ i)) +
      2 * (s.card : ℝ) * log (1-ρ) - 8 * (1-ρ) * (s.card : ℝ)^2 ≤
        chordEnergy s θ ρ := by
  have hp := after_four _ _ (chordEnergy_series s θ ρ h0 h1)
  have hw := after_four _ _ (weight_series ρ h0 h1)
  have hb : -(2 * (s.card:ℝ)) * (-log (1-ρ) - ∑ j ∈ Finset.range 5, radialWeight ρ j) ≤
      chordEnergy s θ ρ - ∑ j ∈ Finset.range 5, pairMode s θ ρ j := by
    refine le_of_tendsto_of_tendsto
      (hw.tendsto_sum_nat.const_mul (-(2 * (s.card:ℝ)))) hp.tendsto_sum_nat ?_
    refine Eventually.of_forall fun N => ?_
    exact tail_lower s (Finset.range N) (fun n i => ((↑(n+5:ℕ)):ℝ) * θ i)
      (fun n => radialWeight ρ (n+5)) (by intro j _; unfold radialWeight; positivity)
  have hes : (∑ j ∈ Finset.range 5, pairMode s θ ρ j) = leadingPairs s θ ρ := by
    norm_num [Finset.sum_range_succ, pairMode, radialWeight, leadingPairs]
  have hew : (∑ j ∈ Finset.range 5, radialWeight ρ j) =
      ρ + ρ^2/2 + ρ^3/3 + ρ^4/4 := by
    norm_num [Finset.sum_range_succ, radialWeight]
  rw [hes, hew] at hb
  linear_combination hb + leading_pairs_lower s θ ρ h0 h1.le

end UniformOddZeta.Fourier
