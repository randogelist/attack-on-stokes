import CollatzDeltaOne.PrimeTransfer.Prices.Chain
import CollatzDeltaOne.PrimeTransfer.Prices.Unconditional
import CollatzDeltaOne.PrimeTransfer.Prices.RefinedStep

/-!
The reduced precision and the iterated odd steps are independent.
The parameter b controls the size of the remainder at each of d steps.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.ChainBound
open CollatzDeltaOne.Positive.Windows.Refined
open CollatzDeltaOne.Positive.Effective
open Filter Topology CollatzAP
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

def estimate : Weighted.Estimate :=
  ⟨chainStart, 60*D+3, K, by decide, by decide, K_nonneg, reserve_bound, weighted_rate⟩

def s : ℕ := 30*D+1
def d : ℕ := 2129195111668
def b : ℕ := 2129195111670
def rank : ℕ := s+d+b+3
def bound : ℝ := 2544000 / 1000000 * floorAt rank

theorem cover (y : ℕ) (hy : y % 3 ≠ 0) :
    ∃ z, z ≡ y [MOD 3^estimate.rank] ∧
      ∃ k : ℕ, k < 2*3^(rank-1) ∧ orbit k z = 4 := by
  obtain ⟨z,k,hk,hz,ho⟩ := Shortcut.chain_reach (s := s) (b := b) (d := d)
    (by decide) (by decide) (by decide) hy
  rw [← show rank-1 = s+d+b+2 by decide] at hk
  rw [← show estimate.rank = 2*s+1 by decide] at hz
  exact ⟨z,hz,k,hk,ho⟩

theorem lower {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ)) : bound ≤ δ :=
  ShortPaths.lower_from estimate rank cover hd

theorem gain : ShortPaths.bound < bound :=
  mul_lt_mul_of_pos_left
    (CollatzDeltaOne.PrimeTransfer.Improved.floor_gain (r := rank) (s := ShortPaths.rank) (by decide))
    (by norm_num : (0:ℝ) < 2544000/1000000)

theorem density : ∃ δ : ℝ, bound ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨δ,_,hu,hd⟩ := ShortPaths.density
  exact ⟨δ, lower hd, hu, hd⟩

/-- Unconditional lower bound for the natural density of positive
starts reaching 1 under the ordinary Collatz map. -/
theorem natural_density :
    ∃ δ : ℝ, 1 / (10:ℝ)^((10:ℕ)^2163015876722564421248706) < δ ∧ δ ≤ 1 ∧
      Tendsto (fun X : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
        atTop (𝓝 δ) := by
  obtain ⟨δ,hl,hu,hd⟩ := density
  have hf : floorAt rank ≤ bound :=
    le_mul_of_one_le_left (floorAt_pos rank).le (by norm_num : (1:ℝ) ≤ 2544000/1000000)
  refine ⟨δ, lt_of_lt_of_le ?_ (hf.trans hl), hu, hd⟩
  exact ShortPaths.decimal (k := 2013981263242611192969) (by decide) (by decide)

#print axioms Shortcut.chain_reach
#print axioms order8
#print axioms weighted_rate
#print axioms gain
#print axioms density
#print axioms natural_density
end CollatzDeltaOne.Positive.Windows.ChainBound
end
