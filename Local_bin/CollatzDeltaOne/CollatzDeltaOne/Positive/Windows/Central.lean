import CollatzDeltaOne.Positive.Windows.Staged
import CollatzDeltaOne.Positive.Windows.CentralEnergy
import CollatzDeltaOne.Positive.Windows.CentralTail
import CollatzDeltaOne.Positive.Windows.CentralCount

/-!
Count only the pairs of central weights against the Fourier estimate.
On the complement, pay for the whole layer with a tilted slice count.
The eighth coefficient moment then controls the sixth histogram moment
with a further factor of 2^322 in the denominator of its constant.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Central
open CollatzDeltaOne.Positive.Effective
open Finset Filter Topology CollatzUniformPrefixBound
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

private theorem modulus {n b h : ℕ} (h₁ : 1000*(h+1) ≤ 503*n) (h₂ : 4*n ≤ 5*b) :
    (3:ℝ)^(h+1) ≤ 2^b := by
  apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ (3:ℝ)^(h+1))
    (by positivity : 0 ≤ (2:ℝ)^b) (by decide : (1000:ℕ) ≠ 0)).mp
  calc
    _ = (3:ℝ)^(1000*(h+1)) := by rw [← pow_mul, Nat.mul_comm (h+1)]
    _ ≤ (3:ℝ)^(503*n) := pow_le_pow_right₀ (by norm_num) h₁
    _ ≤ (2:ℝ)^(800*n) := by
      rw [pow_mul, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) n
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem central_layer {n a b h i : ℕ}
    (hn : 2^336 ≤ n) (hab : a+b=n) (ha : a=n/5) (hi : i ≤ h)
    (hi' : |2*(i:ℝ)-(a:ℝ)| ≤ 2*((n:ℝ)/2^161))
    (hj' : |2*((h-i:ℕ):ℝ)-(b:ℝ)| ≤ 2*((n:ℝ)/2^161)) :
    (n:ℝ)^8 * defect h (layer a b h i) ≤ 6 * 11^8 * 2^1546 * (2:ℝ)^n := by
  have hn' : 1000 ≤ (n:ℝ) := by exact_mod_cast (show 1000 ≤ n by omega)
  have he : (a:ℝ)+(b:ℝ) = (n:ℝ) := by exact_mod_cast hab
  have ha' : (n:ℝ) ≤ 5*((a:ℝ)+1) := by exact_mod_cast (show n ≤ 5*(a+1) by omega)
  have hw : (n:ℝ)/2^161 ≤ (n:ℝ)/1000 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (by norm_num)
  have hh : 1000*(h+1) ≤ 503*n := by
    rw [Nat.cast_sub hi] at hj'
    have h' : (1000:ℝ)*((h:ℝ)+1) ≤ 503*(n:ℝ) := by
      linarith only [hn',he,hw,(abs_le.mp hi').2,(abs_le.mp hj').2]
    exact_mod_cast h'
  have hr : (n:ℝ) ≤ 11*((i:ℝ)+1) := by
    linarith only [hn',ha',hw,(abs_le.mp hi').1]
  have hc := center (h := h) (a := a) (b := b) (i := i) (k := 8)
    (by positivity : 0 ≤ (2:ℝ)^1546) (modulus (b := b) hh (by omega))
    (fun z hz => Staged.stage8 h z hz a i (h-i) (by omega))
  rw [hab] at hc
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hr 8)
    (show 0 ≤ defect h (layer a b h i) from sum_nonneg fun _ _ => abs_nonneg _)).trans ?_
  rw [mul_pow, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 11^8)).trans_eq (by ring)

private theorem outer_layer {n a b h i : ℕ}
    (hn : 2^336 ≤ n) (hab : a+b=n)
    (hout : ¬ (|2*(i:ℝ)-(a:ℝ)| ≤ 2*((n:ℝ)/2^161) ∧
      |2*((h-i:ℕ):ℝ)-(b:ℝ)| ≤ 2*((n:ℝ)/2^161))) :
    (n:ℝ)^8 * defect h (layer a b h i) ≤ 4 * (2:ℝ)^n / 2^322 := by
  have hc : (n:ℝ)^11 * (((slice a i).card:ℝ) * (slice b (h-i)).card) ≤ (2:ℝ)^n := by
    rw [show (2:ℝ)^n = 2^a * 2^b by rw [← pow_add, hab]]
    by_cases h₁ : |2*(i:ℝ)-(a:ℝ)| ≤ 2*((n:ℝ)/2^161)
    · have h₂ : 2*((n:ℝ)/2^161) < |2*((h-i:ℕ):ℝ)-(b:ℝ)| :=
        lt_of_not_ge (fun e => hout ⟨h₁,e⟩)
      rw [mul_left_comm]
      exact mul_le_mul (slice_bound _ _) (tail hn (by omega : b ≤ n) h₂)
        (by positivity) (by positivity)
    · rw [← mul_assoc]
      exact mul_le_mul (tail hn (by omega : a ≤ n) (lt_of_not_ge h₁))
        (slice_bound _ _) (by positivity) (by positivity)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hs : (2:ℝ)^322 ≤ (n:ℝ)^3 :=
    (show (2:ℝ)^322 ≤ n by exact_mod_cast (show (2:ℕ)^322 ≤ n by omega)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hn' (by decide : (1:ℕ) ≤ 3))
  rw [le_div_iff₀ (by positivity)]
  have he : 0 ≤ defect h (layer a b h i) := sum_nonneg fun _ _ => abs_nonneg _
  calc
    _ ≤ (n:ℝ)^8 * defect h (layer a b h i) * (n:ℝ)^3 :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (n:ℝ)^11 * defect h (layer a b h i) := by ring
    _ ≤ (n:ℝ)^11 * (4 * (((slice a i).card:ℝ) * (slice b (h-i)).card)) :=
      mul_le_mul_of_nonneg_left (layer_basic a b h i) (by positivity)
    _ ≤ _ := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hc (by norm_num)

private theorem layers (a b : ℕ) :
    err (a+b) ≤ ∑ h ∈ range (a+b+1), ∑ i ∈ range (h+1), defect h (layer a b h i) := by
  unfold err
  apply sum_le_sum
  intro h _
  calc
    _ ≤ ∑ x : Res h, ∑ i ∈ range (h+1), |diff h (layer a b h i) x| := by
      apply sum_le_sum
      intro x _
      simp only [diff, freq_layers, mul_sum, ← sum_sub_distrib]
      exact abs_sum_le_sum_abs _ _
    _ = _ := by unfold defect; exact sum_comm

def total : ℝ := (16 + 18 * (6 * 11^8 * 2^1546)) / 2^322

theorem histogram (n : ℕ) (hn : 2^336 ≤ n) :
    (n:ℝ)^6 * err n ≤ total * (2:ℝ)^n := by
  let a := n/5
  let b := n-a
  have hab : a+b=n := Nat.add_sub_of_le (Nat.div_le_self n 5)
  let w := (n:ℝ)/2^161
  let A := 6 * 11^8 * 2^1546 * (2:ℝ)^n
  let B := 4 * (2:ℝ)^n / 2^322
  let F := fun h i => (n:ℝ)^8 * defect h (layer a b h i)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hw : 1 ≤ w := by
    unfold w
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast (show (2:ℕ)^161 ≤ n by omega)
  have hB : 0 ≤ B := by unfold B; positivity
  have hh : (∑ h ∈ range (n+1), ∑ i ∈ range (h+1), F h i) ≤
      ((n:ℝ)+1)^2 * B + 18*w^2*A := by
    refine Central.count (A := A) hab hw (by unfold A; positivity) hB F ?_
    intro h _ i hi
    split
    · rename_i he
      exact (central_layer hn hab rfl hi he.1 he.2).trans (le_add_of_nonneg_left hB)
    · rename_i he
      rw [add_zero]
      exact outer_layer hn hab he
  have hsum : (n:ℝ)^8 * err n ≤ ∑ h ∈ range (n+1), ∑ i ∈ range (h+1), F h i := by
    have hl := layers a b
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
    _ = _ := by unfold A B w total; ring

def start : ℕ := 100 * 2^336
def bound : ℝ := floorAt (TowardOne.Median.rank start)

theorem fourth_budget :
    Rate.constant * total + Rate.constant * geom 6 (99/100) ≤
      25 * (((2^336:ℕ):ℝ))^4 := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  norm_num [total, Rate.constant, geom, ConditionalClosure.Reciprocal20.expConstant,
    Nat.factorial]

private theorem from_fourth {D : ℕ} (hD : 500 ≤ D)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : ∀ t : ℕ, D ≤ t → (t:ℝ)^6 * err t ≤ A * (2:ℝ)^t)
    (hg : ∀ n : ℕ, ((n:ℝ)+1)^6 * (99/100:ℝ)^n ≤ B)
    (hc : Rate.constant*A + Rate.constant*B ≤ 25*(D:ℝ)^4) :
    ∃ δ : ℝ, floorAt (TowardOne.Median.rank (100*D)) ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  have ht : 50000 ≤ 100*D := Nat.mul_le_mul_left 100 hD
  have hs : 0 ≤ Rate.constant := by unfold Rate.constant; positivity
  refine TowardOne.Median.close_at_rank (le_trans (by decide : 2 ≤ (50000:ℕ)) ht)
    (K := Rate.tailCostAt 3 D A B) (by unfold Rate.tailCostAt; positivity)
    ?_ (Rate.linear_rate_from 3 hD he hg)
  have hp : (0:ℝ) < D := Nat.cast_pos.mpr (by omega)
  rw [Rate.tailCostAt, Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  exact hc.trans_eq (by ring)

theorem density : 0 < bound ∧
    ∃ δ : ℝ, bound ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨hb, hg⟩ := geom_bound 6 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  exact ⟨floorAt_pos _, from_fourth (D := 2^336) (by decide)
    (by unfold total; positivity : 0 ≤ total) hb histogram hg fourth_budget⟩

theorem digits_le : TowardOne.Median.rank start ≤ 2*10^103 := by decide

theorem decimal :
    ∃ δ : ℝ, Checked.decimalFloor 103 < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) :=
  Checked.decimal_of_digits 103 (TowardOne.Median.rank start) digits_le density.2

#print axioms tail
#print axioms count
#print axioms center
#print axioms histogram
#print axioms fourth_budget
#print axioms decimal

end CollatzDeltaOne.Positive.Windows.Central
end
