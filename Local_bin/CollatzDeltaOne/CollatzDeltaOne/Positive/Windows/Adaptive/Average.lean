import CollatzDeltaOne.Positive.Windows.Adaptive.Restricted
import CollatzDeltaOne.Positive.Windows.Adaptive.Key

/-!
Each fibre costs at most twelve times uniform mass. The restricted
Parseval estimate pays back a factor of four on the occupied keys.
The resulting second moment has constant three.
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


open Dyadic (model block total_card)

private theorem fibre {l g : ℕ} (hg : 2 ≤ g) (hl : (2^(2*g-3))^2+2 ≤ 4*l)
    (S : Finset ℕ) (hs : Spaced (2^(2*g-3)) S) :
    (∑ p ∈ S, ((CollatzUniformPrefixBound.slice (2*l) p).card:ℝ)) * 2^(2*g) ≤ 12*4^l := by
  have he : ∃ r : ℕ, 2^(2*g-3) = 2*r := by
    refine ⟨2^(2*g-4), ?_⟩
    rw [← pow_succ', show 2*g-4+1 = 2*g-3 by omega]
  have h := Quadratic.mass he (by decide : 2 ≤ 2) (by omega : (2+1)*((2^(2*g-3))^2+2) ≤ 12*l) S hs
  have hc : 2*(∑ p ∈ S, ((CollatzUniformPrefixBound.slice (2*l) p).card:ℝ))*2^(2*g-3) ≤ (2+1)*4^l := by
    simp only [slice_card]
    exact_mod_cast h
  have h2 : (2:ℝ)^(2*g) = 2^(2*g-3)*8 := by
    rw [show (8:ℝ) = 2^3 by norm_num, ← pow_add, Nat.sub_add_cancel (by omega)]
  rw [h2]
  linarith only [hc]

private theorem energy {l g : ℕ} (hg : 2 ≤ g) (hl : (2^(2*g-3))^2+2 ≤ 4*l)
    (S : Finset ℕ) (f : ℕ → ZMod (2^(2*g)))
    (hstep : ∀ p : ℕ, f p = f 0 * 3^p)
    (hne : ¬ (4:ℤ) ∣ ((f 0).val:ℤ))
    (hs : ∀ p q : ℕ, q < p → f p = f q → 2^(2*g-3) ≤ p-q) (k : ℕ) :
    (∑ p ∈ S, ((CollatzUniformPrefixBound.slice (2*l) p).card:ℝ) * ‖model (2*g) (f p) k‖^2) ≤
      3*4^l*((CollatzUniformPrefixBound.slice (2*g) k).card:ℝ) := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(2*g))
  rw [regroup S (S.image f) f (fun p hp => mem_image_of_mem f hp), sum_mul]
  calc
    _ ≤ 12*4^l * ∑ u ∈ S.image f, ‖model (2*g) u k‖^2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro u _
      let T := S.filter fun p => f p = u
      have hh := fibre hg hl T (fun p hp q hq hlt =>
        hs p q hlt (((mem_filter.mp hp).2).trans (mem_filter.mp hq).2.symm))
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (sq_nonneg ‖model (2*g) u k‖))
      rw [mul_right_comm _ ((2:ℝ)^(2*g)) (‖model (2*g) u k‖^2)]
      conv_rhs => lhs; rw [sum_mul]
      refine le_of_eq (congrArg (fun x : ℝ => x*2^(2*g)) (sum_congr rfl ?_))
      intro p hp
      rw [(mem_filter.mp hp).2]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (restricted hg f hstep hne S k)
        (by positivity : (0:ℝ) ≤ 3*4^l)
      linarith only [hh]

private theorem young {d : ℕ} {M y : ℝ} (hd : (25/8)*((d:ℝ)+1)*M^2 ≤ 2^d) :
    M*y ≤ 2^d/(2*((d:ℝ)+1)) + y^2/(25/4) := by
  have hh : (25/16)*M^2 ≤ 2^d/(2*((d:ℝ)+1)) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [hd])
  linarith only [hh,sq_nonneg (25*M-8*y)]

theorem average {h l g : ℕ} {M : ℝ}
    (hg : 2 ≤ g) (hl : (2^(2*g-3))^2+2 ≤ 4*l)
    (hM : 0 < M) (hmax : M ≤ 5^8) (hd : (25/8)*(((2*g:ℕ):ℝ)+1)*M^2 ≤ 2^(2*g))
    (S : Finset ℕ) (hS : S ⊆ range (2*l+1))
    (u : ℕ → Res h) (f : ℕ → ZMod (2^(2*g)))
    (hstep : ∀ p : ℕ, f p = f 0 * 3^p)
    (hne : ¬ (4:ℤ) ∣ ((f 0).val:ℤ))
    (hs : ∀ p q : ℕ, q < p → f p = f q → 2^(2*g-3) ≤ p-q)
    (ha : ∀ p ∈ S, ∀ k : ℕ, ‖block h (u p) (2*g) k‖ ≤
      ‖model (2*g) (f p) k‖ + ((CollatzUniformPrefixBound.slice (2*g) k).card:ℝ)/2^40) :
    M * (∑ p ∈ S, ((CollatzUniformPrefixBound.slice (2*l) p).card:ℝ) *
      ∑ k ∈ range (2*g+1), ‖block h (u p) (2*g) k‖) ≤
      (99/100) * (2:ℝ)^(2*l) * 2^(2*g) := by
  let V := (2:ℝ)^(2*g)
  let A := V / (2*(((2*g:ℕ):ℝ)+1))
  let w := fun p => ((CollatzUniformPrefixBound.slice (2*l) p).card:ℝ)
  let c := fun k => ((CollatzUniformPrefixBound.slice (2*g) k).card:ℝ)
  have hw : (∑ p ∈ S, w p) ≤ 4^l := by
    refine (sum_le_sum_of_subset_of_nonneg hS (fun p _ _ => Nat.cast_nonneg (α := ℝ) (CollatzUniformPrefixBound.slice (2*l) p).card)).trans_eq ?_
    unfold w
    rw [total_card, pow_mul, show (2:ℝ)^2=4 by norm_num]
  have one (k : ℕ) : M * (∑ p ∈ S, w p * ‖block h (u p) (2*g) k‖) ≤
      4^l * (A + c k/1000) + 3*4^l*c k/(25/4) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ p ∈ S, (w p * (A + c k/1000) +
          w p * ‖model (2*g) (f p) k‖^2/(25/4)) := by
        apply sum_le_sum
        intro p hp
        have h1 := mul_le_mul_of_nonneg_left (ha p hp k) hM.le
        have h2 := young (y := ‖model (2*g) (f p) k‖) hd
        have h3 := mul_le_mul_of_nonneg_right hmax (Nat.cast_nonneg (α := ℝ) (CollatzUniformPrefixBound.slice (2*g) k).card : 0 ≤ c k)
        have h4 : M * ‖block h (u p) (2*g) k‖ ≤
            A + c k/1000 + ‖model (2*g) (f p) k‖^2/(25/4) := by
          unfold A V
          unfold c at h3 ⊢
          linarith only [h1,h2,h3, Nat.cast_nonneg (α := ℝ) (CollatzUniformPrefixBound.slice (2*g) k).card]
        rw [mul_left_comm]
        exact (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) (CollatzUniformPrefixBound.slice (2*l) p).card : 0 ≤ w p)).trans_eq (by ring)
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_mul, ← sum_div]
        exact add_le_add (mul_le_mul_of_nonneg_right hw (add_nonneg
          (by unfold A V; positivity : 0 ≤ A) (div_nonneg (Nat.cast_nonneg
            (CollatzUniformPrefixBound.slice (2*g) k).card) (by norm_num))))
          (div_le_div_of_nonneg_right (energy hg hl S f hstep hne hs k) (by norm_num))
  simp only [mul_sum]
  rw [sum_comm]
  have hsum := sum_le_sum (s := range (2*g+1)) (fun k _ => one k)
  simp only [mul_sum] at hsum
  refine hsum.trans ?_
  have hcard : ∑ k ∈ range (2*g+1), c k = V := total_card (2*g)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul, ← sum_div, ← sum_div, ← mul_sum, hcard, Nat.cast_succ]
  have hA : (((2*g:ℕ):ℝ)+1)*A = V/2 := by unfold A; field_simp
  rw [hA, pow_mul (2:ℝ) 2 l, show (2:ℝ)^2=4 by norm_num]
  unfold V
  linarith only [show (0:ℝ) ≤ 4^l*2^(2*g) by positivity]

end CollatzDeltaOne.Positive.Windows.Adaptive
end
