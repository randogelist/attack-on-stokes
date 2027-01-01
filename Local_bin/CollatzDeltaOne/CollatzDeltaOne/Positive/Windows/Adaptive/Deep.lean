import CollatzDeltaOne.Positive.Windows.Adaptive.Average
import CollatzDeltaOne.Positive.Windows.Adaptive.Tilt

/-!
Let the caller specify the residual multiplier R. Only the
typical weights pay it, and the block length can change with
the amount of the word left after the middle segment.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Adaptive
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


open Eighth
open Dyadic (keys approx block block_le coeff_block)

private theorem residual {k i h j : ℕ} {z : Res h} {C M R : ℝ}
    (hM : 0 < M) (hpow : R^k ≤ M^8) (t : ℕ)
    (hij : i+j=h)
    (ih : ∀ a b : ℕ, a+b=h → (root ((a:ℝ)+1))^k * coeff h z t a b ≤ C)
    (s : ℕ) (hs : s ≤ i) (he : (i:ℝ)+1 ≤ R * (((i-s:ℕ):ℝ)+1)) :
    (root ((i:ℝ)+1))^k * coeff h z t (i-s) (j+s) ≤ M * C := by
  have hw : (root ((i:ℝ)+1))^k ≤ M * (root (((i-s:ℕ):ℝ)+1))^k := by
    apply (pow_le_pow_iff_left₀ (pow_nonneg (root_nonneg _) _)
      (mul_nonneg hM.le (pow_nonneg (root_nonneg _) _)) (by decide : (8:ℕ) ≠ 0)).mp
    rw [mul_pow, eighth_pow (by positivity), eighth_pow (by positivity)]
    refine (pow_le_pow_left₀ (by positivity) he k).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  refine (mul_le_mul_of_nonneg_right hw (coeff_nonneg h z t (i-s) (j+s))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ih (i-s) (j+s) (by omega)) hM.le

private theorem regular {k i h j p d : ℕ} {z : Res h} {C M R : ℝ}
    (hM : 0 < M) (hpow : R^k ≤ M^8) (t : ℕ)
    (hij : i+j=h) (hp : ∀ s ≤ p+d, s ≤ i ∧ (i:ℝ)+1 ≤ R * (((i-s:ℕ):ℝ)+1))
    (ih : ∀ a b : ℕ, a+b=h → (root ((a:ℝ)+1))^k * coeff h z t a b ≤ C) :
    (root ((i:ℝ)+1))^k * (coeff h z (t+d) (i-p) (j+p) * 2^d) ≤
      (M*C) * ∑ q ∈ range (d+1), ‖block h (z*3^(j+p)*2^t) d q‖ := by
  refine (mul_le_mul_of_nonneg_left (coeff_block h z t (i-p) (j+p) d)
    (pow_nonneg (root_nonneg _) _)).trans ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum ?_
  intro q hq
  have hq' := mem_range.mp hq
  rw [mul_left_comm, Nat.sub_sub, Nat.add_assoc, mul_comm (M*C)]
  exact mul_le_mul_of_nonneg_left (residual (z := z) hM hpow t hij ih
    (p+q) (hp (p+q) (by omega)).1 (hp (p+q) (by omega)).2) (norm_nonneg _)

theorem deep {k i h j l g : ℕ} {z : Res h} {C M R : ℝ}
    (t : ℕ) (s : ℤ)
    (hi : 2^27 ≤ i) (hij : i+j=h) (hl : i/2048 ≤ l)
    (hu : l+1 ≤ i) (hf : (2^(2*g-3))^2+2 ≤ 4*(l+1))
    (hg : 2 ≤ g) (htop : 2*g ≤ 70) (hC : 1 ≤ C)
    (hM : 0 < M) (hmax : M ≤ 5^8) (hpow : R^k ≤ M^8)
    (hd : (25/8)*(((2*g:ℕ):ℝ)+1)*M^2 ≤ 2^(2*g))
    (hbound : ∀ a ≤ l+1+i/384+2*g, a ≤ i ∧ (i:ℝ)+1 ≤ R * (((i-a:ℕ):ℝ)+1))
    (hb : red z (t+2*g+2*(l+1)) j (fun _ => 0) 0 = 4^l*s)
    (hs : ¬ (4:ℤ) ∣ s)
    (hA : (root ((i:ℝ)+1))^k ≤ ((i:ℝ)+1)^8)
    (ih : ∀ a b : ℕ, a+b=h → (root ((a:ℝ)+1))^k * coeff h z t a b ≤ C) :
    (root ((i:ℝ)+1))^k * coeff h z (t+2*g+2*(l+1)) i j ≤ C := by
  let L := l+1
  let A := (root ((i:ℝ)+1))^k
  let W := fun p => ((CollatzUniformPrefixBound.slice (2*L) p).card:ℝ)
  let F := fun p => A * (coeff h z (t+2*g) (i-p) (j+p) * (2:ℝ)^(2*g))
  let G := typical i L
  let I := range (2*L+1)
  let S := I.filter G
  let T := I.filter (fun p => ¬ G p)
  let U := fun p => z*3^(j+p)*2^t
  have hA0 : 0 ≤ A := pow_nonneg (root_nonneg _) _
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨v,hv,hx,hgap⟩ := keys z t s hg hij (by omega) hb hs
  obtain ⟨hstep,hne⟩ := orbit (j := j) hg hs v U hv
  have hgood : (∑ p ∈ S, W p * F p) ≤ C * ((99/100)*2^(2*L)*2^(2*g)) := by
    have hav := average hg hf hM hmax hd S (filter_subset _ _) U
      (fun p => (v p : ZMod (2^(2*g)))) hstep hne hgap (by
        intro p hp q
        obtain ⟨hp',hp''⟩ := (show typical i L p from (mem_filter.mp hp).2)
        exact approx (U p) (3^j*(s*3^p)) (v p) (hv p) (hx p (by omega)) htop q)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hav hC0)
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp',hp''⟩ := (show typical i L p from (mem_filter.mp hp).2)
    have hr : F p ≤ (M*C) * ∑ q ∈ range (2*g+1), ‖block h (U p) (2*g) q‖ :=
      regular (p := p) (d := 2*g) (z := z) hM hpow t hij (fun a ha => hbound a (by omega)) ih
    exact (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) (CollatzUniformPrefixBound.slice (2*L) p).card : 0 ≤ W p)).trans_eq (by ring)
  have hbad : (∑ p ∈ T, W p * F p) ≤ C * ((1/100)*2^(2*L)*2^(2*g)) := by
    have ht : A * (∑ p ∈ T, W p) ≤ (1/100)*2^(2*L) :=
      tail_charge (l := L) hi (by omega) (by omega) hA T (filter_subset _ _) (fun p hp =>
        (mem_filter.mp hp).2)
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hC)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ 2^(2*g)))
    rw [mul_sum, sum_mul]
    apply sum_le_sum
    intro p _
    have hh : F p ≤ A * (1*2^(2*g)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (coeff_le_one h z (t+2*g) (i-p) (j+p)) (by positivity)) hA0
    exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (CollatzUniformPrefixBound.slice (2*L) p).card : 0 ≤ W p)).trans_eq (by ring)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(2*L))
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (coeff_block h z (t+2*g) i j (2*L)) hA0).trans ?_
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(2*g))
  calc
    _ ≤ ∑ p ∈ I, W p * F p := by
      rw [mul_sum, sum_mul]
      refine sum_le_sum ?_
      intro p _
      rw [mul_left_comm, mul_assoc]
      refine (mul_le_mul_of_nonneg_right (block_le _ _ _ _)
        (mul_nonneg (mul_nonneg hA0 (coeff_nonneg _ _ _ _ _)) (by positivity))).trans_eq ?_
      unfold W F
      ring
    _ ≤ _ := by
      rw [← sum_filter_add_sum_filter_not I G (fun p => W p * F p)]
      exact (add_le_add hgood hbad).trans_eq (by ring)

end CollatzDeltaOne.Positive.Windows.Adaptive
end
