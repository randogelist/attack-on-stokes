import CollatzDeltaOne.PrimeTransfer.Prices.NarrowDensity
import CollatzDeltaOne.PrimeTransfer.Prices.IntervalTransfer
import CollatzDeltaOne.PrimeTransfer.Prices.SourceProof

/-!
Shared replay target. Each transfer is explicit about its additional
inputs. The iterated path bound is unconditional.
-/
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

/-- All the results refer to the same limit for the ordinary map. -/
theorem narrow_bounds :
    ∃ δ : ℝ, Tendsto (fun n : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (n + 1) : ℝ) / (n:ℝ))
        atTop (𝓝 δ) ∧ δ ≤ 1 ∧
      Positive.Windows.NarrowBound.bound ≤ δ ∧
      (∀ p : ℕ, (∀ N : ℕ, 4 ≤ N → N ≤ 2^p * Intervals.D N) → 3 / (2:ℝ)^p ≤ δ) ∧
      (Route certifiedGrid SourceProof.sampleSet → 1.54281805130709276 / 2^36840 < δ) := by
  obtain ⟨δ,hl,hu,hd⟩ := Positive.Windows.NarrowBound.density
  refine ⟨δ,hd,hu,hl,?_,?_⟩
  · intro p h
    obtain ⟨d,hb,_,hlim⟩ := Intervals.transfer h
    have hh : Tendsto CollatzDeltaOne.share atTop (𝓝 d) := hlim
    exact hb.trans_eq (tendsto_nhds_unique hh hd)
  · intro a
    obtain ⟨d,hb,_,hlim⟩ := SourceProof.via_sample a
    have hh : Tendsto CollatzDeltaOne.share atTop (𝓝 d) := hlim
    exact hb.trans_eq (tendsto_nhds_unique hh hd)

theorem refined_bounds :
    ∃ δ : ℝ, Tendsto (fun n : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (n + 1) : ℝ) / (n:ℝ))
        atTop (𝓝 δ) ∧ δ ≤ 1 ∧
      Positive.Windows.ChainBound.bound ≤ δ ∧
      (∀ p : ℕ, (∀ N : ℕ, 4 ≤ N → N ≤ 2^p * Intervals.D N) → 3 / (2:ℝ)^p ≤ δ) ∧
      (Route certifiedGrid SourceProof.sampleSet → 1.54281805130709276 / 2^36840 < δ) := by
  obtain ⟨δ,hd,hu,hl,hi,hp⟩ := narrow_bounds
  have h := Positive.Windows.RampBound.gain.trans Positive.Windows.NarrowBound.gain
  exact ⟨δ,hd,hu,h.le.trans hl,hi,hp⟩

/-- Retain the original short-path interface as a corollary. -/
theorem bounds :
    ∃ δ : ℝ, Tendsto (fun n : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (n + 1) : ℝ) / (n:ℝ))
        atTop (𝓝 δ) ∧ δ ≤ 1 ∧
      Positive.Windows.ShortPaths.bound ≤ δ ∧
      (∀ p : ℕ, (∀ N : ℕ, 4 ≤ N → N ≤ 2^p * Intervals.D N) → 3 / (2:ℝ)^p ≤ δ) ∧
      (Route certifiedGrid SourceProof.sampleSet → 1.54281805130709276 / 2^36840 < δ) := by
  obtain ⟨δ,hd,hu,hl,hi,hp⟩ := refined_bounds
  exact ⟨δ,hd,hu,Positive.Windows.ChainBound.gain.le.trans hl,hi,hp⟩

#print axioms Positive.Shortcut.chain_reach
#print axioms Positive.Windows.ChainBound.natural_density
#print axioms SourceProof.sampleWeights
#print axioms Intervals.from_fast_count
#print axioms Positive.Windows.NarrowBound.natural_density
#print axioms narrow_bounds
#print axioms refined_bounds
#print axioms bounds
end CollatzDeltaOne.PrimeTransfer.Prices
