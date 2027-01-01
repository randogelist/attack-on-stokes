import CollatzDeltaOne.Positive.Windows.Quadratic.Comparison

/-!
Use the two centered translates of a block of even length W.
Spacing makes each family disjoint. The mean square displacement
is (W²+2)/12, so the required row length grows linearly with K.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Quadratic
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open CollatzDeltaOne.Positive.TowardOne.Window
open CollatzDeltaOne.Positive.TowardOne.Fan
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

private theorem row_total (l : ℕ) (T : Finset ℤ) :
    (∑ z ∈ T, row l z) ≤ (4:ℝ)^l := by
  let I := (range (2*l+1)).image (fun i : ℕ => (i:ℤ))
  calc
    _ ≤ ∑ z ∈ I ∪ T, row l z :=
      sum_le_sum_of_subset_of_nonneg subset_union_right (fun z _ _ => row_nonneg _ _)
    _ = ∑ z ∈ I, row l z := by
      symm
      refine sum_subset subset_union_left ?_
      intro z _ hz
      apply row_outside
      intro hh
      exact hz (mem_image.mpr ⟨z.toNat, mem_range.mpr (by omega), by simp [hh.1]⟩)
    _ = _ := by
      unfold I
      rw [sum_image (by intro i _ j _ he; change (i:ℤ) = (j:ℤ) at he; exact_mod_cast he)]
      simp only [row_nat]
      rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
      norm_num

private theorem translated {l W : ℕ} (S : Finset ℕ) (hs : Spaced W S)
    (f : ℕ → ℤ) (hf : ∀ i < W, ∀ j < W, f i < f j + (W:ℤ))
    (hi : Function.Injective f) :
    (∑ p ∈ S, ∑ i ∈ range W, row l ((p:ℤ) + f i)) ≤ (4:ℝ)^l := by
  let F : ℕ × ℕ → ℤ := fun a => (a.1:ℤ) + f a.2
  let U := S ×ˢ range W
  have hinj : Set.InjOn F (↑U : Set (ℕ × ℕ)) := by
    rintro ⟨p,i⟩ hpi ⟨q,j⟩ hqj he
    obtain ⟨hp,hi'⟩ := mem_product.mp hpi
    obtain ⟨hq,hj'⟩ := mem_product.mp hqj
    have hij := hf i (mem_range.mp hi') j (mem_range.mp hj')
    have hji := hf j (mem_range.mp hj') i (mem_range.mp hi')
    change (p:ℤ)+f i = (q:ℤ)+f j at he
    have hpq : p = q := by
      rcases lt_trichotomy p q with h|h|h
      · have := hs q hq p hp h
        omega
      · exact h
      · have := hs p hp q hq h
        omega
    exact Prod.ext hpq (hi (show f i = f j by omega))
  have h := row_total l (U.image F)
  rw [sum_image hinj] at h
  unfold U at h
  rw [sum_product] at h
  exact h

private theorem squares (n : ℕ) (x : ℝ) :
    (∑ i ∈ range n, ((i:ℝ)-x)^2) =
      (n:ℝ)*(((n:ℝ)-1)*(2*n-1)/6 - ((n:ℝ)-1)*x + x^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem shifted {l r : ℕ} (p : ℤ) (hr : r^2 ≤ l+1) (i : ℕ) (hi : i < 2*r) :
    2 * ((l:ℝ)+1-((i:ℝ)-r)^2) * row l p ≤
      ((l:ℝ)+1) * (row l (p+((i:ℤ)-r)) + row l (p+((r:ℤ)-i))) := by
  rcases le_total i r with h|h
  · have H := symmetric l p (r-i) ((Nat.pow_le_pow_left (by omega : r-i ≤ r) 2).trans hr)
    rw [Nat.cast_sub h, show p-↑(r-i:ℕ) = p+((i:ℤ)-r) by omega,
      show p+↑(r-i:ℕ) = p+((r:ℤ)-i) by omega, sub_sq_comm (r:ℝ) i] at H
    exact H
  · have H := symmetric l p (i-r) ((Nat.pow_le_pow_left (by omega : i-r ≤ r) 2).trans hr)
    rw [Nat.cast_sub h, show p-↑(i-r:ℕ) = p+((r:ℤ)-i) by omega,
      show p+↑(i-r:ℕ) = p+((i:ℤ)-r) by omega, add_comm (row l _)] at H
    exact H

private theorem block {l W r : ℕ} (p : ℤ) (he : W = 2*r) (hr : r^2 ≤ l+1) :
    2 * (W:ℝ) * ((l:ℝ)+1-((W:ℝ)^2+2)/12) * row l p ≤
      ((l:ℝ)+1) * ((∑ i ∈ range W, row l (p+((i:ℤ)-r))) +
        ∑ i ∈ range W, row l (p+((r:ℤ)-i))) := by
  have H := sum_le_sum (s := range W) (fun i hi =>
    shifted p hr i (by rw [← he]; exact mem_range.mp hi))
  rw [← sum_mul, ← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    squares, ← mul_sum, sum_add_distrib] at H
  refine le_trans (le_of_eq ?_) H
  rw [he, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- An estimate uniform over all separated sets, including the boundary. -/
theorem mass {l W K : ℕ} (even : ∃ r : ℕ, W = 2*r) (hk : 2 ≤ K)
    (hl : (K+1)*(W^2+2) ≤ 12*l) (S : Finset ℕ) (hs : Spaced W S) :
    K * (∑ p ∈ S, Nat.choose (2*l) p) * W ≤ (K+1)*4^l := by
  obtain ⟨r,he⟩ := even
  have hr : r^2 ≤ l+1 := by
    have H := (Nat.mul_le_mul_right (W^2+2) (show 3 ≤ K+1 by omega)).trans hl
    rw [he, mul_pow] at H
    omega
  have ht := sum_le_sum (s := S) (fun p _ => block (l := l) (p:ℤ) he hr)
  rw [← mul_sum, ← mul_sum, sum_add_distrib] at ht
  have hu := translated (l := l) S hs (fun i => (i:ℤ)-r)
    (by intro i hi j hj; omega) (by intro i j h; change (i:ℤ)-r = (j:ℤ)-r at h; omega)
  have hv := translated (l := l) S hs (fun i => (r:ℤ)-i)
    (by intro i hi j hj; omega) (by intro i j h; change (r:ℤ)-i = (r:ℤ)-j at h; omega)
  have hh := ht.trans (mul_le_mul_of_nonneg_left (add_le_add hu hv) (by positivity))
  let B := ∑ p ∈ S, row l p
  let L := (l:ℝ)+1
  let A := ((W:ℝ)^2+2)/12
  have hb : 0 ≤ B := sum_nonneg (fun _ _ => row_nonneg _ _)
  have hL : 0 < L := by unfold L; positivity
  have hcost : ((K:ℝ)+1)*A ≤ L := by
    have h : ((K:ℝ)+1)*((W:ℝ)^2+2) ≤ 12*l := by exact_mod_cast hl
    unfold A L
    linarith
  have hmass : (K:ℝ)*B*W ≤ ((K:ℝ)+1)*4^l := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*L)
    calc
      _ = 2*(W:ℝ)*B*((K:ℝ)*L) := by ring
      _ ≤ 2*(W:ℝ)*B*(((K:ℝ)+1)*(L-A)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hcost]) (by positivity)
      _ = ((K:ℝ)+1) * (2*(W:ℝ)*(L-A)*B) := by ring
      _ ≤ ((K:ℝ)+1) * (L * ((4:ℝ)^l + 4^l)) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
  unfold B at hmass
  simp only [row_nat] at hmass
  exact_mod_cast hmass

#print axioms mass
end CollatzDeltaOne.Positive.Windows.Quadratic
end
