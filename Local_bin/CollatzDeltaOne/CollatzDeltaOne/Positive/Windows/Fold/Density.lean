import CollatzDeltaOne.Positive.Windows.Fold.Moments
import CollatzDeltaOne.Positive.Windows.Fold.Tail
import CollatzDeltaOne.Positive.Windows.Eighth.Density

/-!
The reflected tree lowers the eighth-moment exponent from 1388 to 1328.
Use the tighter good-word barrier and a band of width n/2^134.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Fold
open CollatzDeltaOne.Positive.Effective
open Finset Filter Topology CollatzUniformPrefixBound
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

def total : ℝ := (16 + 18 * (6 * 11^8 * 2^1328)) / 2^268

theorem histogram (n : ℕ) (hn : 2^281 ≤ n) :
    (n:ℝ)^6 * err n ≤ total * (2:ℝ)^n := by
  have hh := Eighth.histogram_from (L := 2^134) order8 (by decide) (by omega : 2^134 ≤ n)
    (by omega) (by
      intro s i hs hfar
      rw [Nat.cast_pow, Nat.cast_ofNat] at hfar
      exact outer_tail hn hs hfar)
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul (2:ℝ) 134 2] at hh
  exact hh

def start : ℕ := 100 * 2^281
def rank : ℕ := TowardOne.Median.rank start
def bound : ℝ := 2127344 / 1000000 * floorAt rank

theorem fourth_budget :
    Rate.reduced * total + Rate.reduced * geom 6 (99/100) ≤
      (109082 / 10000) * (((2^281:ℕ):ℝ))^4 := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  norm_num [total, Rate.reduced, geom, ConditionalClosure.Reciprocal20.expConstant,
    Nat.factorial]

open CollatzDeltaOne.PrimeTransfer

theorem lower {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ)) : bound ≤ δ := by
  obtain ⟨hb,hg⟩ := geom_bound 6 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  have hr := Rate.linear_rate_with 3 ((3:ℝ)^3+1) le_rfl (D := 2^281) (by decide)
    histogram hg
  have hs : 0 ≤ Rate.reduced := by unfold Rate.reduced; positivity
  have ha : 0 ≤ total := by unfold total; positivity
  refine ReserveGain.from_rate (T := start) (by decide)
    (K := (Rate.reduced * total + Rate.reduced * geom 6 (99/100)) / (((2^281:ℕ):ℝ)^3))
    (by positivity) ?_ hr hd
  rw [start, Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  exact fourth_budget.trans_eq (by ring)

/-- Strict improvement over the previous eighth-step bound. -/
theorem gain : Eighth.bound < bound :=
  mul_lt_mul_of_pos_left
    (Improved.floor_gain (r := rank) (s := Eighth.rank) (by decide))
    (by norm_num)

theorem density : ∃ δ : ℝ, bound ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨δ,_,hu,hd⟩ := ReserveGain.density
  exact ⟨δ, lower hd, hu, hd⟩

theorem digits_le : rank ≤ 2*10^86 := by decide

/-- Natural density of the positive starts reaching 1 under the ordinary map.
The count excludes the endpoint X+1. -/
theorem natural_density :
    ∃ δ : ℝ, 1 / (10:ℝ)^((10:ℕ)^((10:ℕ)^86)) < δ ∧ δ ≤ 1 ∧
      Tendsto (fun X : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
        atTop (𝓝 δ) := by
  obtain ⟨δ,hl,hu,hd⟩ := density
  have hf : floorAt rank ≤ bound := by
    exact le_mul_of_one_le_left (floorAt_pos rank).le (by norm_num : (1:ℝ) ≤ 2127344/1000000)
  exact Checked.decimal_of_digits 86 rank digits_le ⟨δ,hf.trans hl,hu,hd⟩

#print axioms histogram
#print axioms fourth_budget
#print axioms gain
#print axioms density
#print axioms natural_density

end CollatzDeltaOne.Positive.Windows.Fold
end
