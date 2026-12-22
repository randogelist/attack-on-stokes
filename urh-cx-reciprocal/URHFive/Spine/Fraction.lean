import Mathlib

/-! E02. The finite Jacobi partial fraction over the rationals.
The two sides obey the same recursion in the degree. -/

set_option autoImplicit false

namespace URHFive

open Finset

def coeff (a l i : ℕ) : ℚ :=
  (-1 : ℚ)^(l-i) * (Nat.choose l i : ℚ) * (Nat.choose (l+i+a-1) l : ℚ)

def frac (a l : ℕ) (t : ℚ) : ℚ :=
  (∏ j ∈ Finset.range l, (t - (a:ℚ) - (j:ℚ))) /
    (∏ j ∈ Finset.range (l+1), (t + (j:ℚ)))

private theorem lastChoose (a l i : ℕ) :
    ((l : ℚ) + 1) * (Nat.choose (l+i+a) (l+1) : ℚ) =
      ((i : ℚ) + a) * (Nat.choose (l+i+a) l : ℚ) := by
  have h := Nat.choose_succ_right_eq (l+i+a) l
  rw [show l+i+a-l = i+a by omega] at h
  rw [mul_comm ((l : ℚ) + 1), mul_comm ((i : ℚ) + a)]
  exact_mod_cast h

private theorem coeffStepZero (a l : ℕ) :
    ((l : ℚ)+1) * coeff a (l+1) 0 = -(a : ℚ) * coeff (a+1) l 0 := by
  unfold coeff
  rw [show l+1+0+a-1 = l+0+a by omega, show l+0+(a+1)-1 = l+0+a by omega]
  have h := lastChoose a l 0
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_add,
    Nat.sub_zero, pow_succ] at h ⊢
  linear_combination - ((-1 : ℚ)^l) * h

private theorem coeffStepSucc (a l i : ℕ) :
    ((l : ℚ)+1) * coeff a (l+1) (i+1) =
      -(a : ℚ) * coeff (a+1) l (i+1) +
        ((a : ℚ) + l + 1) * coeff (a+2) l i := by
  have hs : (-1 : ℚ)^(l-(i+1)) * (Nat.choose l (i+1) : ℚ) =
      -((-1 : ℚ)^(l-i) * (Nat.choose l (i+1) : ℚ)) := by
    by_cases hi : i < l
    · rw [show l-i = l-(i+1)+1 by omega, pow_succ]
      ring
    · rw [Nat.choose_eq_zero_of_lt (show l < i+1 by omega)]
      simp
  have hpas : ((i : ℚ) + 1 + a) * (Nat.choose (l+1) (i+1) : ℚ) =
      (a : ℚ) * (Nat.choose l (i+1) : ℚ) +
        ((a : ℚ)+l+1) * (Nat.choose l i : ℚ) := by
    have h : ((l : ℚ)+1) * (Nat.choose l i : ℚ) =
        (Nat.choose (l+1) (i+1) : ℚ) * ((i : ℚ)+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq l i
    rw [Nat.choose_succ_succ', Nat.cast_add] at h ⊢
    linarith only [h]
  have hlast := lastChoose a l (i+1)
  rw [Nat.cast_add, Nat.cast_one] at hlast
  unfold coeff
  rw [show l+1-(i+1) = l-i by omega, show l+1+(i+1)+a-1 = l+(i+1)+a by omega,
    show l+(i+1)+(a+1)-1 = l+(i+1)+a by omega,
    show l+i+(a+2)-1 = l+(i+1)+a by omega]
  linear_combination
    ((-1 : ℚ)^(l-i) * (Nat.choose (l+1) (i+1) : ℚ)) * hlast +
    ((-1 : ℚ)^(l-i) * (Nat.choose (l+(i+1)+a) l : ℚ)) * hpas +
    ((a : ℚ) * (Nat.choose (l+(i+1)+a) l : ℚ)) * hs

private theorem sumStep (a l : ℕ) (t : ℚ) :
    ((l : ℚ)+1) * (∑ i ∈ range (l+1+1), coeff a (l+1) i / (t + (i:ℚ))) =
      -(a : ℚ) * (∑ i ∈ range (l+1), coeff (a+1) l i / (t + (i:ℚ))) +
        ((a : ℚ)+l+1) * (∑ i ∈ range (l+1), coeff (a+2) l i / (t+1 + (i:ℚ))) := by
  let f := fun i : ℕ => coeff a (l+1) i / (t + (i:ℚ))
  let p := fun i : ℕ => coeff (a+1) l i / (t + (i:ℚ))
  let r := fun i : ℕ => coeff (a+2) l i / (t+1 + (i:ℚ))
  have hz : ((l : ℚ)+1) * f 0 = -(a : ℚ) * p 0 := by
    simp only [f, p, ← mul_div_assoc, coeffStepZero]
  have hp : (∑ i ∈ range (l+1+1), p i) = ∑ i ∈ range (l+1), p i := by
    rw [sum_range_succ p (l+1)]
    simp [p, coeff, Nat.choose_eq_zero_of_lt (show l < l+1 by omega)]
  have hs : ((l : ℚ)+1) * (∑ i ∈ range (l+1), f (i+1)) =
      -(a : ℚ) * (∑ i ∈ range (l+1), p (i+1)) +
        ((a : ℚ)+l+1) * (∑ i ∈ range (l+1), r i) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [f, p, r]
    rw [← mul_div_assoc, coeffStepSucc, add_div,
      show t + ((i+1 : ℕ) : ℚ) = t+1+(i:ℚ) by push_cast; ring]
    simp only [mul_div_assoc]
  change ((l : ℚ)+1) * (∑ i ∈ range (l+1+1), f i) =
    -(a : ℚ) * (∑ i ∈ range (l+1), p i) +
      ((a : ℚ)+l+1) * (∑ i ∈ range (l+1), r i)
  rw [← hp, sum_range_succ' f (l+1), sum_range_succ' p (l+1),
    mul_add, hz, hs, mul_add (-(a : ℚ))]
  ring

private theorem fracStep (a l : ℕ) (t : ℚ) (ht : 0 < t) :
    ((l : ℚ)+1) * frac a (l+1) t =
      -(a : ℚ) * frac (a+1) l t + ((a : ℚ)+l+1) * frac (a+2) l (t+1) := by
  let N := ∏ j ∈ range l, (t - ((a+1 : ℕ) : ℚ) - (j:ℚ))
  let D := ∏ j ∈ range (l+1+1), (t + (j:ℚ))
  have hn : (∏ j ∈ range (l+1), (t - (a:ℚ) - (j:ℚ))) = N * (t-a) := by
    rw [prod_range_succ']
    simp only [Nat.cast_zero, sub_zero]
    refine congrArg (fun q : ℚ => q * (t-a)) ?_
    refine prod_congr rfl fun j _ => ?_
    push_cast
    ring
  have hn' : (∏ j ∈ range l, (t+1 - ((a+2 : ℕ):ℚ) - (j:ℚ))) = N := by
    refine prod_congr rfl fun j _ => ?_
    push_cast
    ring
  have hd : (∏ j ∈ range (l+1), (t + (j:ℚ))) * (t + ((l:ℚ)+1)) = D := by
    unfold D
    rw [prod_range_succ _ (l+1), Nat.cast_add, Nat.cast_one]
  have hd' : (∏ j ∈ range (l+1), (t+1 + (j:ℚ))) * t = D := by
    unfold D
    rw [prod_range_succ' _ (l+1)]
    simp only [Nat.cast_zero, add_zero]
    refine congrArg (fun q : ℚ => q * t) ?_
    refine prod_congr rfl fun j _ => ?_
    push_cast
    ring
  have hp : frac (a+1) l t = N * (t + ((l:ℚ)+1)) / D := by
    unfold frac
    rw [← hd, mul_div_mul_right _ _ (by positivity : t + ((l:ℚ)+1) ≠ 0)]
  have hr : frac (a+2) l (t+1) = N * t / D := by
    unfold frac
    rw [hn', ← hd', mul_div_mul_right _ _ ht.ne']
  have hf : frac a (l+1) t = N * (t-a) / D := by
    unfold frac
    rw [hn]
  rw [hf, hp, hr]
  ring

/-- Finite Jacobi partial fractions, for every positive integer shift. -/
theorem jacobi_fraction (a l : ℕ) (ha : 0 < a) (t : ℚ) (ht : 0 < t) :
    (∑ i ∈ Finset.range (l+1), coeff a l i / (t + (i:ℚ))) = frac a l t := by
  induction l generalizing a t with
  | zero => simp [coeff, frac]
  | succ l ih =>
    have h₁ : (∑ i ∈ range (l+1), coeff (a+1) l i / (t + (i:ℚ))) =
        frac (a+1) l t := by apply ih <;> positivity
    have h₂ : (∑ i ∈ range (l+1), coeff (a+2) l i / (t+1 + (i:ℚ))) =
        frac (a+2) l (t+1) := by apply ih <;> positivity
    apply mul_left_cancel₀ (by positivity : ((l : ℚ)+1) ≠ 0)
    rw [sumStep, fracStep a l t ht, h₁, h₂]

end URHFive

#print axioms URHFive.jacobi_fraction
