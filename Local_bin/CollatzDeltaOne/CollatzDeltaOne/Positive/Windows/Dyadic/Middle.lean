import CollatzDeltaOne.Positive.Windows.Dyadic.Average
import CollatzDeltaOne.Positive.Windows.Dyadic.Shallow
import CollatzDeltaOne.Positive.Windows.Peak.Tail

/-!
Use the previous exponential tilt at n = 2i. The cutoff here
controls only the upper tail of the middle weight.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Dyadic
open CollatzDeltaOne.Positive.Trimmed.Optimized.Cross
open CollatzDeltaOne.Positive.Trimmed.Optimized
open Filter Topology
open CollatzDeltaOne.Positive.TowardOne.Fan
open CollatzDeltaOne.Positive.TowardOne
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open CollatzDeltaOne.Positive.TowardOne.Window
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000
open CollatzDeltaOne.Positive.Effective


private theorem log_budget {n : ℝ} (hn : 2^41 ≤ n) :
    11 * Real.log n ≤ n * (1 / 2^16)^2 := by
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity : (0:ℝ) < 2^41) hn
  have hx : 1 ≤ n / 2^41 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact hn
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < n / 2^41)
  rw [Real.log_div hn0.ne' (by positivity), Real.log_pow, Nat.cast_ofNat] at he
  rw [show n * (1 / 2^16)^2 = 512 * (n / 2^41) by ring]
  linarith only [hx, ht, he]

private theorem upper {i l p : ℕ} (hi : 2^40 ≤ i) (hl : l ≤ i)
    (hp : l+i/32768 < p) :
    (((2*i:ℕ):ℝ))^11 * ((CollatzUniformPrefixBound.slice (2*l) p).card:ℝ) ≤ (2:ℝ)^(2*l) := by
  let u := (1:ℝ) / 2^16
  have hn : (2:ℝ)^41 ≤ ((2*i:ℕ):ℝ) := by
    exact_mod_cast (show 2^41 ≤ 2*i by omega)
  have hd : 2*((2*i:ℕ):ℝ)*u ≤ 2*(p:ℝ)-((2*l:ℕ):ℝ) := by
    have hh : (i:ℝ)+32768*(l:ℝ) ≤ 32768*p := by
      exact_mod_cast (show i+32768*l ≤ 32768*p by omega)
    unfold u
    push_cast
    linarith only [hh]
  have hu : 0 < u := by unfold u; positivity
  exact Peak.from_tilt (a := 1+u) (lt_of_lt_of_le (by positivity) hn) (by positivity)
    (Peak.log_tilt hu (by norm_num [u]) (Nat.cast_nonneg (2*l))
      (Nat.cast_le.mpr (by omega)) hd (log_budget hn))

theorem tail_charge {i l : ℕ} {A : ℝ} (hi : 2^40 ≤ i) (hl : l ≤ i)
    (hA : A ≤ ((i:ℝ)+1)^8)
    (S : Finset ℕ) (hS : S ⊆ range (2*l+1))
    (hf : ∀ p ∈ S, l+i/32768 < p) :
    A * (∑ p ∈ S, ((CollatzUniformPrefixBound.slice (2*l) p).card:ℝ)) ≤ (1/100)*(2:ℝ)^(2*l) := by
  let n : ℝ := ((2*i:ℕ):ℝ)
  have hn : 1000 ≤ n := by unfold n; exact_mod_cast (show 1000 ≤ 2*i by omega)
  have hn' : 0 < n := by linarith
  have ha : A ≤ n^8 := hA.trans (pow_le_pow_left₀ (by positivity)
    (show (i:ℝ)+1 ≤ n by unfold n; exact_mod_cast (show i+1 ≤ 2*i by omega)) 8)
  have hc : (S.card:ℝ) ≤ 2*n := by
    have h := card_le_card hS
    rw [card_range] at h
    unfold n
    exact_mod_cast (show S.card ≤ 2*(2*i) by omega)
  have hs := sum_le_sum (s := S) (fun p hp => upper hi hl (hf p hp))
  rw [← mul_sum, sum_const, nsmul_eq_mul] at hs
  have h2 : (2:ℝ)*n ≤ (1/100)*n^3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000) hn 2
    linarith only [mul_le_mul_of_nonneg_right h hn'.le,hn']
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
  apply le_of_mul_le_mul_left _ (pow_pos hn' 3)
  rw [← mul_assoc, ← pow_add]
  exact (hs.trans (mul_le_mul_of_nonneg_right (hc.trans h2) (by positivity))).trans_eq (by ring)

#print axioms average
#print axioms shallow
#print axioms tail_charge
end CollatzDeltaOne.Positive.Windows.Dyadic
end
