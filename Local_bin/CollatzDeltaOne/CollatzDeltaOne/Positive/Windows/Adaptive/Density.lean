import CollatzDeltaOne.Positive.Windows.Adaptive.Moments
import CollatzDeltaOne.Positive.Windows.Adaptive.Tail
import CollatzDeltaOne.Positive.Windows.Dyadic.Density

/-!
Adapting the block size to the depth and restricting Parseval
saves 126 bits on the eighth moment.
With width n/2^39 this gives a cutoff of (41*2^83).
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Adaptive
open CollatzDeltaOne.Positive.Effective
open Finset Filter Topology CollatzUniformPrefixBound
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

def total : ℝ := (16 + 18 * (6 * 11^8 * 2^370)) / 2^78

theorem histogram (n : ℕ) (hn : (41*2^83) ≤ n) :
    (n:ℝ)^6 * err n ≤ total * (2:ℝ)^n := by
  have hh := Eighth.histogram_from (L := 2^39) order8 (by decide) (by omega : 2^39 ≤ n)
    (by omega) (by
      intro s i hs hfar
      rw [Nat.cast_pow, Nat.cast_ofNat] at hfar
      exact outer_tail (by omega : 2^88 ≤ n) hs hfar)
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul (2:ℝ) 39 2] at hh
  exact hh

def start : ℕ := 100 * (41*2^83)
def rank : ℕ := TowardOne.Median.rank start
def bound : ℝ := 2127344 / 1000000 * floorAt rank

theorem fourth_budget :
    Rate.reduced * total + Rate.reduced * geom 6 (99/100) ≤
      (109082 / 10000) * ((((41*2^83):ℕ):ℝ))^4 := by
  norm_num [total, Rate.reduced, geom, ConditionalClosure.Reciprocal20.expConstant,
    Nat.factorial]

open CollatzDeltaOne.PrimeTransfer

theorem lower {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ)) : bound ≤ δ := by
  obtain ⟨hb,hg⟩ := geom_bound 6 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  have hr := Rate.linear_rate_with 3 ((3:ℝ)^3+1) le_rfl (D := (41*2^83)) (by decide)
    histogram hg
  have hs : 0 ≤ Rate.reduced := by unfold Rate.reduced; positivity
  have ha : 0 ≤ total := by unfold total; positivity
  refine ReserveGain.from_rate (T := start) (by decide)
    (K := (Rate.reduced * total + Rate.reduced * geom 6 (99/100)) / ((((41*2^83):ℕ):ℝ)^3))
    (by positivity) ?_ hr hd
  rw [start, Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  exact fourth_budget.trans_eq (by ring)

/-- Strict improvement over the previous dyadic bound. -/
theorem gain : Dyadic.bound < bound :=
  mul_lt_mul_of_pos_left
    (Improved.floor_gain (r := rank) (s := Dyadic.rank) (by decide))
    (by norm_num)

theorem density : ∃ δ : ℝ, bound ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨δ,_,hu,hd⟩ := ReserveGain.density
  exact ⟨δ, lower hd, hu, hd⟩

theorem digits_le : rank ≤ 2*10^28 := by decide

/-- Natural density of the positive starts reaching 1 under the ordinary map.
The count excludes the endpoint X+1. -/
theorem natural_density :
    ∃ δ : ℝ, 1 / (10:ℝ)^((10:ℕ)^((10:ℕ)^28)) < δ ∧ δ ≤ 1 ∧
      Tendsto (fun X : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
        atTop (𝓝 δ) := by
  obtain ⟨δ,hl,hu,hd⟩ := density
  have hf : floorAt rank ≤ bound := by
    exact le_mul_of_one_le_left (floorAt_pos rank).le (by norm_num : (1:ℝ) ≤ 2127344/1000000)
  exact Checked.decimal_of_digits 28 rank digits_le ⟨δ,hf.trans hl,hu,hd⟩

#print axioms restricted
#print axioms average
#print axioms histogram
#print axioms fourth_budget
#print axioms gain
#print axioms density
#print axioms natural_density

end CollatzDeltaOne.Positive.Windows.Adaptive
end
