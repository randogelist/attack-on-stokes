/- Adapted from Level.Descent.Coupling.Curvature by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Coupling.FairPair

/-!
# A concave function of the count gap

A second difference pays for both possible holding credits at a
move. The valuation sum and a geometric series keep the first
difference proportional to the cutoff.
-/

@[expose] public section
namespace Fuse.Couple
open Finset Linear

private lemma raw_fee (j : ℕ) : fee j ≤ j+4 := by
  unfold fee
  by_cases hz : j = 0
  · simp [hz]
  have h : 2 ^ padicValNat 2 j ≤ j := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) pow_padicValNat_dvd
  have h' : padicValNat 2 j < 2^(padicValNat 2 j) := Nat.lt_two_pow_self
  omega

private lemma fee_prefix (n : ℕ) : (∑ i ∈ range n, (fee (i+1) : ℝ)) ≤ 6 * n := by
  have h : (∑ i ∈ range n, fee (i+1)) ≤ 6*n :=
    (sum_le_sum (fun i _ => Nat.le_succ (fee (i+1)))).trans (fee_sum n)
  exact_mod_cast h

private lemma total_fee (M : ℕ) (hM : 0 < M) :
    (∑ j ∈ range M, (2 + (fee j : ℝ) + fee (j+2))) ≤ 24*(M:ℝ) := by
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have h := fee_prefix (M+1)
  rw [sum_range_succ'] at h
  push_cast at h
  have h1 : (∑ j ∈ range M, (fee j : ℝ)) ≤ 6*(M:ℝ)+4 := by
    apply le_trans (b := ∑ j ∈ range (M+1), (fee j : ℝ))
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)
    rw [sum_range_succ']
    have h0 : (fee 0 : ℝ) ≤ 4 := by exact_mod_cast raw_fee 0
    exact add_le_add (fee_prefix M) h0
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  linarith only [h,h1,hm,Nat.cast_nonneg (α := ℝ) (fee 1)]

private noncomputable def tail (i : ℕ) : ℝ := 100*((i:ℝ)+106)*disc i

private lemma tail_le (n : ℕ) :
    (∑ i ∈ range n, ((i:ℝ)+7)*disc i) + tail n ≤ 10600 := by
  induction n with
  | zero => norm_num [tail,disc]
  | succ n ih =>
    rw [sum_range_succ]
    unfold tail at *
    rw [disc_succ,Nat.cast_succ]
    linarith only [ih]

private lemma tail_nonneg (i : ℕ) : 0 ≤ tail i := by
  have := disc_pos i
  unfold tail
  positivity

private lemma weighted_fee (i : ℕ) : (fee i:ℝ) * disc i ≤ 10600 := by
  have h : (fee i:ℝ) ≤ (i:ℝ)+7 := by exact_mod_cast (by have := raw_fee i; omega : fee i ≤ i+7)
  apply (mul_le_mul_of_nonneg_right h (disc_pos i).le).trans
  have hn := tail_le (i+1)
  rw [sum_range_succ] at hn
  have hz : 0 ≤ ∑ j ∈ range i, ((j:ℝ)+7)*disc j :=
    sum_nonneg (fun j _ => mul_nonneg (by positivity) (disc_pos j).le)
  linarith only [hz,hn,tail_nonneg (i+1)]

theorem price_bound {M : ℕ} (hM : 0 < M) (i : ℕ) :
    price M i * fee i ≤ 2^16 * (M:ℝ) * (1+(i:ℝ)) := by
  have h : (fee i:ℝ) ≤ (i:ℝ)+4 := by exact_mod_cast raw_fee i
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have ha := mul_le_mul_of_nonneg_left (weighted_fee i) (Nat.cast_nonneg (α := ℝ) M)
  have hb := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) i)
  unfold price
  linarith only [h,hm,ha,hb,Nat.cast_nonneg (α := ℝ) i]

private noncomputable def charge (M i : ℕ) :=
  2*price M (i+1) + price M i * fee i + price M (i+2) * fee (i+2)

private lemma charge_nonneg (M i : ℕ) : 0 ≤ charge M i := by
  have h := price_nonneg M i
  have h1 := price_nonneg M (i+1)
  have h2 := price_nonneg M (i+2)
  unfold charge
  positivity

private lemma charge_le (M i : ℕ) :
    charge M i ≤ 2 + (fee i:ℝ) + fee (i+2) +
      (8*(M:ℝ))*(((i:ℝ)+7)*disc i) := by
  have hi : (fee i : ℝ) ≤ (i:ℝ)+4 := by exact_mod_cast raw_fee i
  have hj : (fee (i+2) : ℝ) ≤ (i:ℝ)+6 := by
    exact_mod_cast (by have := raw_fee (i+2); omega : fee (i+2) ≤ i+6)
  have hu := disc_pos i
  have hp := mul_le_mul_of_nonneg_left hi (show 0 ≤ (M:ℝ)*disc i by positivity)
  have hq := mul_le_mul_of_nonneg_left hj (show 0 ≤ (M:ℝ)*disc i by positivity)
  have h0 : 0 ≤ (M:ℝ)*disc i := by positivity
  have hf := mul_nonneg h0 (Nat.cast_nonneg (α := ℝ) (fee (i+2)))
  unfold charge price
  rw [disc_succ (i+1),disc_succ i]
  linarith only [hp,hq,h0,hf]

private lemma sum_bound (M : ℕ) (hM : 0 < M) :
    (∑ i ∈ range M, charge M i) ≤ 2^22 * (M:ℝ) := by
  apply (sum_le_sum (s := range M) (fun i _ => charge_le M i)).trans
  rw [sum_add_distrib, ← mul_sum]
  have h := total_fee M hM
  have hc : (∑ i ∈ range M, ((i:ℝ)+7)*disc i) ≤ 10600 := by
    linarith only [tail_le M,tail_nonneg M]
  have hs := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) M)
  linarith only [h,hs,Nat.cast_nonneg (α := ℝ) M]

private noncomputable def slope (M i : ℕ) : ℝ :=
  M + (∑ j ∈ range M, charge M j) - (∑ j ∈ range (min i M), charge M j)

private lemma slope_low (M i : ℕ) : (M:ℝ) ≤ slope M i := by
  have h := sum_le_sum_of_subset_of_nonneg (range_mono (min_le_right i M))
    (fun j _ _ => charge_nonneg M j)
  unfold slope
  linarith only [h]

private lemma slope_up {M : ℕ} (hM : 0 < M) (i : ℕ) : slope M i ≤ 2^23 * (M:ℝ) := by
  have h : 0 ≤ ∑ j ∈ range (min i M), charge M j := sum_nonneg (fun j _ => charge_nonneg M j)
  unfold slope
  linarith only [h,sum_bound M hM,Nat.cast_nonneg (α := ℝ) M]

theorem curve_exists (M : ℕ) (hM : 0 < M) : ∃ f, Curve M f := by
  refine ⟨fun j => ∑ i ∈ range j, slope M i,by simp,?_,?_,?_⟩
  · intro j
    have h := sum_le_sum (s := range j) (fun i _ => slope_low M i)
    simpa [mul_comm] using h
  · intro j
    have h := sum_le_sum (s := range j) (fun i _ => slope_up hM i)
    simpa [mul_comm,mul_left_comm,mul_assoc] using h
  · rintro (_|j) hj hm
    · omega
    have hd : slope M j - slope M (j+1) = charge M j := by
      unfold slope
      rw [min_eq_left (by omega : j ≤ M), min_eq_left hm.le, sum_range_succ (charge M) j]
      ring
    simp only [Nat.add_sub_cancel, sum_range_succ]
    unfold charge at hd
    linarith only [hd]

end Fuse.Couple
end
