import CollatzUniformPrefixBound.Spine.Block

/-!
Truncate before taking the mean. The one-bit identity for the fair
offset yields a logarithmic upper bound by induction.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Steering
open Finset CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 1500000

def cap (x : ℝ) : ℝ := 4 * Real.log ((x+2)/2)

def trimmedOffset {n : ℕ} (x : ℝ) (u : Word n) : ℝ :=
  min ((offset u : ℝ)/2^n) x

theorem trimmed_nonneg {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (u : Word n) :
    0 ≤ trimmedOffset x u := le_min (by positivity) hx

private theorem cap_low {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) : x ≤ cap x := by
  let y := (x+2)/2
  have hy : 0 < y := by unfold y; positivity
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [Real.log_inv] at h
  have h' : y⁻¹ ≤ 1-x/4 := by
    rw [← one_div]
    apply (div_le_iff₀ hy).mpr
    unfold y
    nlinarith only [hx,mul_nonneg hx (sub_nonneg.mpr hu)]
  change x ≤ 4 * Real.log y
  linarith only [h,h']

private theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x ≤ x / y + y - 2 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  linarith only [h, Real.log_le_sub_one_of_pos hy]

private theorem cap_step {x : ℝ} (hx : 1/2 ≤ x) :
    cap (2*x) + 3*cap ((2*x-1)/3) + 1 ≤ 4*cap x := by
  let y := (x+2)/2
  let a := (2*x+2)/2
  let b := ((2*x-1)/3+2)/2
  have hy : 0 < y := by unfold y; linarith only [hx]
  have ha : 0 < a := by unfold a; linarith only [hx]
  have hb : 0 < b := by unfold b; linarith only [hx]
  have h₁ := tangent (div_pos ha hy) (by norm_num : (0:ℝ) < 3/2)
  have h₂ := tangent (div_pos hb hy) (by norm_num : (0:ℝ) < 3/4)
  rw [Real.log_div ha.ne' hy.ne'] at h₁
  rw [Real.log_div hb.ne' hy.ne'] at h₂
  have he : a/y + 6*(b/y) = 6 := by
    rw [← mul_div_assoc, ← add_div]
    apply (div_eq_iff hy.ne').mpr
    unfold a b y
    ring
  change 4*Real.log a + 3*(4*Real.log b) + 1 ≤ 4*(4*Real.log y)
  linarith only [h₁,h₂,he]

private theorem split_min {x : ℝ} (z : ℝ) :
    min (z/2) x + min ((1+3*z)/2) x =
      (min z (2*x) + 3*min z ((2*x-1)/3) + 1)/2 := by
  simp only [min_def]
  split_ifs <;> linarith

private theorem one_word (g : ℕ → ℕ → ℝ) :
    (∑ v : Word 1, g (wt v) (offset v)) = g 0 0 + g 1 1 := by
  rw [CollatzUniformPrefixBound.sum_cons 0]
  simp only [wt_head,offset_head, Bool.toNat_false, Bool.toNat_true]
  simp [wt,offset,Word,Fintype.card_fun]

private theorem split_cap (n : ℕ) (x : ℝ) :
    (∑ w : Word (n+1), trimmedOffset x w) =
      ((∑ w : Word n, trimmedOffset (2*x) w) +
       3*(∑ w : Word n, trimmedOffset ((2*x-1)/3) w) + 2^n)/2 := by
  let f : ℕ → ℕ → ℝ := fun _ a => min ((a:ℝ)/2^(n+1)) x
  change (∑ w : Word (n+1), f (wt w) (offset w)) = _
  rw [word_split n 1 f]
  have ho : (∑ _ : Word n, (1:ℝ)) = 2^n := by simp [Word,Fintype.card_fun]
  rw [← ho, mul_sum, ← sum_add_distrib, ← sum_add_distrib, sum_div]
  refine sum_congr rfl ?_
  intro u _
  rw [one_word (fun h a => f (wt u + h) (2^n*a+3^h*offset u))]
  simp only [f,trimmedOffset, mul_zero,zero_add,mul_one,one_mul,pow_zero,pow_one,
    Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have he : ((2:ℝ)^n + 3*(offset u:ℝ)) / 2^(n+1) =
      (1+3*((offset u:ℝ)/2^n))/2 := by rw [pow_succ]; field_simp <;> ring
  rw [he,show (offset u:ℝ) / 2^(n+1) = ((offset u:ℝ)/2^n)/2 by
    rw [pow_succ]; field_simp <;> ring]
  exact split_min _

theorem capped_first_moment (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ w : Word n, trimmedOffset x w) ≤ cap x * 2^n := by
  induction n generalizing x with
  | zero =>
    have h : 0 ≤ cap x := by
      unfold cap
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [hx]))
    simpa [trimmedOffset,offset,Word,min_eq_left hx] using h
  | succ n ih =>
    rcases le_total x (1/2) with hl | hl
    · calc
        _ ≤ ∑ _w : Word (n+1), cap x := sum_le_sum fun w _ =>
          (min_le_right _ _).trans (cap_low hx hl)
        _ = _ := by simp [Word,Fintype.card_fun,mul_comm]
    · rw [split_cap,pow_succ (2:ℝ) n]
      have h := mul_le_mul_of_nonneg_right (cap_step hl)
        (show (0:ℝ) ≤ 2^n by positivity)
      linarith only [h,ih (x := 2*x) (by linarith only [hl]),
        ih (x := (2*x-1)/3) (by linarith only [hl])]

theorem early_moment (n : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    (∑ w : Word n, trimmedOffset (Real.exp (9*a/2)) w) ≤ 18*a * 2^n := by
  have he : 2 ≤ Real.exp (9*a/2) := by
    linarith only [ha,Real.add_one_le_exp (9*a/2)]
  refine (capped_first_moment n (Real.exp_pos (9*a/2)).le).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hi := Real.log_le_log (by positivity : 0 < (Real.exp (9*a/2)+2)/2)
    (show (Real.exp (9*a/2)+2)/2 ≤ Real.exp (9*a/2) by linarith only [he])
  rw [Real.log_exp] at hi
  unfold cap
  linarith only [hi]

#print axioms early_moment

end CollatzDeltaOne.Positive.Single.Steering
end
