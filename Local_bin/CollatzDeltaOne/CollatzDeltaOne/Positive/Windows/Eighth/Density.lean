import CollatzDeltaOne.Positive.Windows.Eighth.Moments
import CollatzDeltaOne.Positive.Windows.Eighth.Tail
import CollatzDeltaOne.Positive.Windows.Peak.Density

/-!
The 56 steps from order one to order eight save 114 bits in the
coefficient. The wider central band costs 22 bits. The remaining
92 bits reduce the cutoff by 23 bits in the fourth-power test.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Eighth
open CollatzDeltaOne.Positive.Effective
open Finset Filter Topology CollatzUniformPrefixBound
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

private theorem central_layer {n a b h i P L : ℕ}
    (moment : Staged.Bound 8 P) (hL : 1000 ≤ L) (hn : L ≤ n) (hab : a+b=n) (ha : a=n/5) (hi : i ≤ h)
    (hi' : |2*(i:ℝ)-(a:ℝ)| ≤ 2*((n:ℝ)/(L:ℝ)))
    (hj' : |2*((h-i:ℕ):ℝ)-(b:ℝ)| ≤ 2*((n:ℝ)/(L:ℝ))) :
    (n:ℝ)^8 * defect h (layer a b h i) ≤ 6 * 11^8 * 2^P * (2:ℝ)^n := by
  have hn' : 1000 ≤ (n:ℝ) := by exact_mod_cast (show 1000 ≤ n by omega)
  have he : (a:ℝ)+(b:ℝ) = (n:ℝ) := by exact_mod_cast hab
  have ha' : (n:ℝ) ≤ 5*((a:ℝ)+1) := by exact_mod_cast (show n ≤ 5*(a+1) by omega)
  have hw : (n:ℝ)/(L:ℝ) ≤ (n:ℝ)/1000 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (by exact_mod_cast hL)
  have hh : 1000*(h+1) ≤ 503*n := by
    rw [Nat.cast_sub hi] at hj'
    have h' : (1000:ℝ)*((h:ℝ)+1) ≤ 503*(n:ℝ) := by
      linarith only [hn',he,hw,(abs_le.mp hi').2,(abs_le.mp hj').2]
    exact_mod_cast h'
  have hr : (n:ℝ) ≤ 11*((i:ℝ)+1) := by
    linarith only [hn',ha',hw,(abs_le.mp hi').1]
  have hc := Central.center (h := h) (a := a) (b := b) (i := i) (k := 8)
    (by positivity : 0 ≤ (2:ℝ)^P) (Peak.modulus (b := b) hh (by omega))
    (fun z hz => moment h z hz a i (h-i) (by omega))
  rw [hab] at hc
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hr 8)
    (show 0 ≤ defect h (layer a b h i) from sum_nonneg fun _ _ => abs_nonneg _)).trans ?_
  rw [mul_pow, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 11^8)).trans_eq (by ring)

private theorem outer_layer {n a b h i L : ℕ}
    (hL : 1000 ≤ L) (hn : L^2 ≤ n)
    (tail : ∀ {s i : ℕ}, s ≤ n → (2:ℝ) * ((n:ℝ)/(L:ℝ)) < |2*(i:ℝ)-(s:ℝ)| →
      (n:ℝ)^11 * ((slice s i).card:ℝ) ≤ 2^s) (hab : a+b=n)
    (hout : ¬ (|2*(i:ℝ)-(a:ℝ)| ≤ 2*((n:ℝ)/(L:ℝ)) ∧
      |2*((h-i:ℕ):ℝ)-(b:ℝ)| ≤ 2*((n:ℝ)/(L:ℝ)))) :
    (n:ℝ)^8 * defect h (layer a b h i) ≤ 4 * (2:ℝ)^n / (L:ℝ)^2 := by
  have hc : (n:ℝ)^11 * (((slice a i).card:ℝ) * (slice b (h-i)).card) ≤ (2:ℝ)^n := by
    rw [show (2:ℝ)^n = 2^a * 2^b by rw [← pow_add, hab]]
    by_cases h₁ : |2*(i:ℝ)-(a:ℝ)| ≤ 2*((n:ℝ)/(L:ℝ))
    · have h₂ : 2*((n:ℝ)/(L:ℝ)) < |2*((h-i:ℕ):ℝ)-(b:ℝ)| :=
        lt_of_not_ge (fun e => hout ⟨h₁,e⟩)
      rw [mul_left_comm]
      exact mul_le_mul (slice_bound _ _) (tail (by omega : b ≤ n) h₂)
        (by positivity) (by positivity)
    · rw [← mul_assoc]
      exact mul_le_mul (tail (by omega : a ≤ n) (lt_of_not_ge h₁))
        (slice_bound _ _) (by positivity) (by positivity)
  have hLn : 1 ≤ L^2 := one_le_pow₀ (by omega)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hLn.trans hn
  have hs : (L:ℝ)^2 ≤ (n:ℝ)^3 :=
    (show (L:ℝ)^2 ≤ n by exact_mod_cast hn).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hn' (by decide : (1:ℕ) ≤ 3))
  have hpos : 0 < L := by omega
  rw [le_div_iff₀ (by positivity)]
  have he : 0 ≤ defect h (layer a b h i) := sum_nonneg fun _ _ => abs_nonneg _
  calc
    _ ≤ (n:ℝ)^8 * defect h (layer a b h i) * (n:ℝ)^3 :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (n:ℝ)^11 * defect h (layer a b h i) := by ring
    _ ≤ (n:ℝ)^11 * (4 * (((slice a i).card:ℝ) * (slice b (h-i)).card)) :=
      mul_le_mul_of_nonneg_left (layer_basic a b h i) (by positivity)
    _ ≤ _ := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hc (by norm_num)

/-- Transfer any eighth-moment estimate and outer-slice bound to the histogram.
L is the denominator of the relative window width. -/
theorem histogram_from {P L n : ℕ} (moment : Staged.Bound 8 P)
    (hL : 1000 ≤ L) (hn : L ≤ n) (hs : L^2 ≤ n)
    (tail : ∀ {s i : ℕ}, s ≤ n → (2:ℝ) * ((n:ℝ)/(L:ℝ)) < |2*(i:ℝ)-(s:ℝ)| →
      (n:ℝ)^11 * ((slice s i).card:ℝ) ≤ 2^s) :
    (n:ℝ)^6 * err n ≤ ((16 + 18 * (6 * 11^8 * 2^P)) / (L:ℝ)^2) * (2:ℝ)^n := by
  have hpos : 0 < L := by omega
  let a := n/5
  let b := n-a
  have hab : a+b=n := Nat.add_sub_of_le (Nat.div_le_self n 5)
  let w := (n:ℝ)/(L:ℝ)
  let A := 6 * 11^8 * 2^P * (2:ℝ)^n
  let B := 4 * (2:ℝ)^n / (L:ℝ)^2
  let F := fun h i => (n:ℝ)^8 * defect h (layer a b h i)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hw : 1 ≤ w := by
    unfold w
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hn
  have hB : 0 ≤ B := by unfold B; positivity
  have hh : (∑ h ∈ range (n+1), ∑ i ∈ range (h+1), F h i) ≤
      ((n:ℝ)+1)^2 * B + 18*w^2*A := by
    refine Central.count (A := A) hab hw (by unfold A; positivity) hB F ?_
    intro h _ i hi
    split
    · rename_i he
      exact (central_layer moment hL hn hab rfl hi he.1 he.2).trans (le_add_of_nonneg_left hB)
    · rename_i he
      rw [add_zero]
      exact outer_layer hL hs tail hab he
  have hsum : (n:ℝ)^8 * err n ≤ ∑ h ∈ range (n+1), ∑ i ∈ range (h+1), F h i := by
    have hl := Peak.layers a b
    rw [hab] at hl
    unfold F
    simp only [← mul_sum]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  have hp : (0:ℝ) < n := by linarith
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  calc
    _ = (n:ℝ)^8 * err n := by ring
    _ ≤ ((n:ℝ)+1)^2 * B + 18*w^2*A := hsum.trans hh
    _ ≤ (2*(n:ℝ))^2 * B + 18*w^2*A :=
      add_le_add (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith only [hn']) 2) hB) le_rfl
    _ = _ := by unfold A B w; ring

def total : ℝ := (16 + 18 * (6 * 11^8 * 2^1388)) / 2^292

theorem histogram (n : ℕ) (hn : 2^304 ≤ n) :
    (n:ℝ)^6 * err n ≤ total * (2:ℝ)^n := by
  have hh := histogram_from (L := 2^146) order8 (by decide) (by omega : 2^146 ≤ n)
    (by omega) (by
      intro s i hs hfar
      rw [Nat.cast_pow, Nat.cast_ofNat] at hfar
      exact outer_tail hn hs hfar)
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul (2:ℝ) 146 2] at hh
  exact hh

def start : ℕ := 100 * 2^304
def rank : ℕ := TowardOne.Median.rank start
def bound : ℝ := 2127344 / 1000000 * floorAt rank

theorem fourth_budget :
    Rate.constant * total + Rate.constant * geom 6 (99/100) ≤
      (109082 / 10000) * (((2^304:ℕ):ℝ))^4 := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  norm_num [total, Rate.constant, geom, ConditionalClosure.Reciprocal20.expConstant,
    Nat.factorial]

open CollatzDeltaOne.PrimeTransfer

theorem lower {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ)) : bound ≤ δ := by
  obtain ⟨hb,hg⟩ := geom_bound 6 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  exact ReserveGain.lower_of_fourth (D := 2^304) (by decide) (A := total)
    (by unfold total; positivity) hb histogram hg fourth_budget hd

/-- Strict improvement over the previous single-peak bound. -/
theorem gain : Peak.bound < bound :=
  mul_lt_mul_of_pos_left
    (Improved.floor_gain (r := rank) (s := Peak.rank) (by decide))
    (by norm_num)

theorem density : ∃ δ : ℝ, bound ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨δ,_,hu,hd⟩ := ReserveGain.density
  exact ⟨δ, lower hd, hu, hd⟩

theorem digits_le : rank ≤ 2*10^93 := by decide

/-- Natural density of the positive starts reaching 1 under the ordinary map.
The count excludes the endpoint X+1. -/
theorem natural_density :
    ∃ δ : ℝ, 1 / (10:ℝ)^((10:ℕ)^((10:ℕ)^93)) < δ ∧ δ ≤ 1 ∧
      Tendsto (fun X : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
        atTop (𝓝 δ) := by
  obtain ⟨δ,hl,hu,hd⟩ := density
  have hf : floorAt rank ≤ bound := by
    exact le_mul_of_one_le_left (floorAt_pos rank).le (by norm_num : (1:ℝ) ≤ 2127344/1000000)
  exact Checked.decimal_of_digits 93 rank digits_le ⟨δ,hf.trans hl,hu,hd⟩

#print axioms histogram
#print axioms fourth_budget
#print axioms gain
#print axioms density
#print axioms natural_density

end CollatzDeltaOne.Positive.Windows.Eighth
end
