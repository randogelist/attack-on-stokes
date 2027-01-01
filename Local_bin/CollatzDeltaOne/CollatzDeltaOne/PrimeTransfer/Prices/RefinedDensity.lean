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

private theorem telescope {x : ℝ} (hx : 0 < x) :
    1 / (x+1)^4 ≤ 1 / (3*x^3) - 1 / (3*(x+1)^3) := by
  field_simp
  nlinarith only [hx, sq_nonneg x, show 0 ≤ x^3 by positivity]

def estimate : Weighted.Estimate where
  start := chainStart
  rank := 3*chainStart/5+3
  cost := fun t => K / ((t:ℝ)+1)^4
  tail := fun t => K / (3*(t:ℝ)^3)
  size := by decide
  large := by decide
  nonneg := fun t => div_nonneg K_nonneg (by positivity)
  tail_nonneg := fun t => div_nonneg K_nonneg (by positivity)
  pay := by
    intro t ht
    have ht' : 0 < t := (by decide : 0 < chainStart).trans_le ht
    have h := mul_le_mul_of_nonneg_left (telescope (Nat.cast_pos.mpr ht')) K_nonneg
    rw [Nat.cast_succ]
    simpa only [mul_sub, ← mul_div_assoc, mul_one] using h
  reserve := by
    intro t ht
    have hp : (0:ℝ) < chainStart := Nat.cast_pos.mpr (by decide)
    refine (div_le_div_of_nonneg_left K_nonneg (by positivity : (0:ℝ) < 3*(chainStart:ℝ)^3) ?_).trans reserve_bound
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (Nat.cast_le.mpr ht) 3) (by norm_num)
  stride := 34
  rate := weighted_rate

def s : ℕ := 3*chainStart/10+1
def d : ℕ := 11187224856
def b : ℕ := 11187224858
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
    ∃ δ : ℝ, 1 / (10:ℝ)^((10:ℕ)^59713636616628236100) < δ ∧ δ ≤ 1 ∧
      Tendsto (fun X : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
        atTop (𝓝 δ) := by
  obtain ⟨δ,hl,hu,hd⟩ := density
  have hf : floorAt rank ≤ bound :=
    le_mul_of_one_le_left (floorAt_pos rank).le (by norm_num : (1:ℝ) ≤ 2544000/1000000)
  refine ⟨δ, lt_of_lt_of_le ?_ (hf.trans hl), hu, hd⟩
  exact ShortPaths.decimal (k := 55599289214737650) (by decide) (by decide)

theorem tower20 :
    ∃ δ : ℝ, 1 / (10:ℝ)^((10:ℕ)^((10:ℕ)^20)) < δ ∧ δ ≤ 1 ∧
      Tendsto (fun X : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
        atTop (𝓝 δ) := by
  obtain ⟨δ,hl,hu,hd⟩ := density
  have hf : floorAt rank ≤ bound :=
    le_mul_of_one_le_left (floorAt_pos rank).le (by norm_num : (1:ℝ) ≤ 2544000/1000000)
  refine ⟨δ, lt_of_lt_of_le ?_ (hf.trans hl), hu, hd⟩
  exact ShortPaths.decimal (k := 55599289214737650) (by decide) (by decide)

theorem tower21 :
    ∃ δ : ℝ, 1 / (10:ℝ)^((10:ℕ)^((10:ℕ)^21)) < δ ∧ δ ≤ 1 ∧
      Tendsto (fun X : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
        atTop (𝓝 δ) := by
  obtain ⟨δ,hl,hu,hd⟩ := density
  have hf : floorAt rank ≤ bound :=
    le_mul_of_one_le_left (floorAt_pos rank).le (by norm_num : (1:ℝ) ≤ 2544000/1000000)
  refine ⟨δ, lt_of_lt_of_le ?_ (hf.trans hl), hu, hd⟩
  exact ShortPaths.decimal (k := 55599289214737650) (by decide) (by decide)

theorem tower22 :
    ∃ δ : ℝ, 1 / (10:ℝ)^((10:ℕ)^((10:ℕ)^22)) < δ ∧ δ ≤ 1 ∧
      Tendsto (fun X : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
        atTop (𝓝 δ) := by
  obtain ⟨δ,hl,hu,hd⟩ := density
  have hf : floorAt rank ≤ bound :=
    le_mul_of_one_le_left (floorAt_pos rank).le (by norm_num : (1:ℝ) ≤ 2544000/1000000)
  refine ⟨δ, lt_of_lt_of_le ?_ (hf.trans hl), hu, hd⟩
  exact ShortPaths.decimal (k := 55599289214737650) (by decide) (by decide)

#print axioms tower20
#print axioms Shortcut.chain_reach
#print axioms paired7
#print axioms weighted_rate
#print axioms gain
#print axioms density
#print axioms natural_density
end CollatzDeltaOne.Positive.Windows.ChainBound
end
