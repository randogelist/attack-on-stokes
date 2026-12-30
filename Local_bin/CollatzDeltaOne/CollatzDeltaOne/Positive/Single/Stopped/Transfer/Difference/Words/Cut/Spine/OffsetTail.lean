import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Spine.Fair

/-!
The real offset has a uniform rational tail. To control the increment
after 2j bits, interpolate this tail with the trivial probability bound
before summing over the first 2j bits. The moment at 7/4 then yields
2 (121/128)^j without a separate exceptional count.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
open Finset CollatzUniformPrefixBound CollatzDeltaOne.Positive.Single.Steering
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

def zed {n : ℕ} (u : Word n) : ℝ := (offset u : ℝ)/2^n

def above (n : ℕ) (x : ℝ) : ℝ :=
  ∑ w : Word n, if x < zed w then (1:ℝ) else 0

private theorem bit_sum (g : ℕ → ℕ → ℝ) :
    (∑ v : Word 1, g (wt v) (offset v)) = g 0 0 + g 1 1 := by
  rw [CollatzUniformPrefixBound.sum_cons 0]
  simp only [wt_head,offset_head, Bool.toNat_false, Bool.toNat_true]
  simp [wt,offset,Word,Fintype.card_fun]

private theorem above_succ (n : ℕ) (x : ℝ) :
    above (n+1) x = above n (2*x) + above n ((2*x-1)/3) := by
  let f := fun (_ : ℕ) (a : ℕ) => if x < (a:ℝ)/2^(n+1) then (1:ℝ) else 0
  change (∑ w : Word (n+1), f (wt w) (offset w)) = _
  unfold above
  rw [word_split n 1 f, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [bit_sum (fun h a => f (wt u + h) (2^n*a+3^h*offset u))]
  simp only [f, zed, mul_zero,zero_add,mul_one,one_mul,pow_zero,pow_one,
    Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have he : ((2:ℝ)^n + 3*(offset u:ℝ)) / 2^(n+1) =
      (1+3*((offset u:ℝ)/2^n))/2 := by rw [pow_succ]; field_simp <;> ring
  rw [he,show (offset u:ℝ) / 2^(n+1) = ((offset u:ℝ)/2^n)/2 by
    rw [pow_succ]; field_simp <;> ring]
  have mark {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
      (if P then (1:ℝ) else 0) = (if Q then (1:ℝ) else 0) := by
    by_cases hp : P
    · rw [if_pos hp, if_pos (h.mp hp)]
    · rw [if_neg hp, if_neg (mt h.mpr hp)]
  refine congrArg₂ (fun a b : ℝ => a + b) ?_ ?_
  all_goals
    apply mark
    constructor <;> intro ht <;> linarith only [ht]

theorem above_trivial (n : ℕ) (x : ℝ) : above n x ≤ 2^n := by
  calc
    _ ≤ ∑ _w : Word n, (1:ℝ) := by
      unfold above
      exact sum_le_sum fun _ _ => by split <;> norm_num
    _ = _ := by simp [Word,Fintype.card_fun]

private theorem tail_step {x : ℝ} (hx : 2 ≤ x) :
    4/(2*x+2) + 4/((2*x-1)/3+2) ≤ 2*(4/(x+2)) := by
  have ha : 0 < 2*x+2 := by linarith
  have hb : 0 < (2*x-1)/3+2 := by linarith
  have hc : 0 < x+2 := by linarith
  have clearDen {a b c : ℝ} (pa : 0 < a) (pb : 0 < b) (pc : 0 < c)
      (h : (a + b) * c ≤ 2 * a * b) :
      4/a + 4/b ≤ 2*(4/c) := by
    field_simp <;> linarith only [h]
  apply clearDen ha hb hc
  linarith only [hx]

theorem above_bound (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    above n x ≤ 2^n * (4/(x+2)) := by
  induction n generalizing x with
  | zero =>
    have h : ¬ x < 0 := not_lt.mpr hx
    simp only [above,zed,offset,Nat.cast_zero,zero_div,if_neg h,sum_const_zero]
    positivity
  | succ n ih =>
    rcases le_total x 2 with h|h
    · exact (above_trivial _ _).trans (le_mul_of_one_le_right (by positivity)
        ((one_le_div (by positivity : 0 < x+2)).mpr (by linarith)))
    · rw [above_succ, pow_succ (2:ℝ) n, mul_assoc]
      refine (add_le_add (ih (show 0 ≤ 2*x by linarith))
        (ih (show 0 ≤ (2*x-1)/3 by linarith))).trans ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (tail_step h) (by positivity)

private theorem interpolate {x u : ℝ} (hx : 0 < x) (hu : 0 < u) (h : 1 ≤ x*u^2) :
    4/(x+2) ≤ 2*u := by
  apply (div_le_iff₀ (by positivity : 0 < x+2)).mpr
  apply le_of_mul_le_mul_right _ hu
  nlinarith only [h, sq_nonneg (2*u-1)]

def threshold (j b : ℕ) : ℝ := (2:ℝ)^(2*j) / 3^b

private theorem threshold_bound (j b : ℕ) :
    4/(threshold j b+2) ≤ 2*((7/4:ℝ)^b/2^j) := by
  apply interpolate (by unfold threshold; positivity) (by positivity)
  have he : threshold j b * ((7/4:ℝ)^b / 2^j)^2 = ((7/4:ℝ)^2/3)^b := by
    unfold threshold
    rw [mul_comm 2 j,pow_mul,div_pow]
    conv_rhs => rw [div_pow]
    rw [← pow_mul (7/4:ℝ) b 2, ← pow_mul (7/4:ℝ) 2 b,mul_comm b 2]
    field_simp <;> ring
  rw [he]
  exact one_le_pow₀ (by norm_num)

theorem increment_iff {n j : ℕ} (u : Word n) (v : Word (2*j)) :
    1 + zed v < (jointCode u v:ℝ)/2^(n+2*j) ↔ threshold j (wt v) < zed u := by
  unfold zed jointCode threshold
  push_cast
  rw [pow_add]
  field_simp
  constructor <;> intro h <;> linarith only [h]

private theorem averaged_tail (n j : ℕ) (x : Word (2*j) → ℝ) :
    (∑ u : Word n, ∑ v : Word (2*j),
      if x v < zed u then (1:ℝ)/2^(n+2*j) else 0) =
      (∑ v, above n (x v)) / 2^(n+2*j) := by
  rw [sum_comm]
  unfold above
  simp only [sum_div,ite_div,zero_div]

theorem increment_tail (n j : ℕ) :
    (∑ u : Word n, ∑ v : Word (2*j), if 1 + zed v < (jointCode u v:ℝ)/2^(n+2*j)
      then (1:ℝ)/2^(n+2*j) else 0) ≤ 2*(121/128:ℝ)^j := by
  simp_rw [increment_iff]
  rw [averaged_tail n j (fun v => threshold j (wt v))]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^(n+2*j))).mpr
  calc
    _ ≤ ∑ v : Word (2*j), ((2:ℝ)^n * 2 / 2^j) * (7/4:ℝ)^wt v := by
      refine sum_le_sum fun v _ => ?_
      refine (above_bound n (show 0 ≤ threshold j (wt v) by unfold threshold; positivity)).trans ?_
      refine (mul_le_mul_of_nonneg_left (threshold_bound j (wt v)) (by positivity : (0:ℝ) ≤ 2^n)).trans_eq ?_
      ring
    _ = _ := by
      rw [← mul_sum,weight_moment,pow_add (2:ℝ) n (2*j),pow_mul,pow_mul]
      have he : ((1:ℝ)+7/4)^2 = (121/128)*2^2*2 := by norm_num
      rw [he,mul_pow,mul_pow]
      field_simp <;> ring

theorem early_tail (n j : ℕ) (a : ℝ) :
    (∑ _u : Word n, ∑ v : Word (2*j), if Real.exp (9*a/2) < zed v
      then (1:ℝ)/2^(n+2*j) else 0) ≤ 4 * Real.exp (-9*a/2) := by
  let x := Real.exp (9*a/2)
  have hx : 0 < x := Real.exp_pos _
  have he : (∑ _u : Word n, ∑ v : Word (2*j), if x < zed v
      then (1:ℝ)/2^(n+2*j) else 0) = (2:ℝ)^n * (above (2*j) x / 2^(n+2*j)) := by
    have hc : Fintype.card (Word n) = 2^n := by simp [Word,Fintype.card_fun]
    rw [sum_const,card_univ,nsmul_eq_mul,hc,Nat.cast_pow,Nat.cast_ofNat]
    unfold above
    simp only [sum_div,ite_div,zero_div]
  rw [he, show -9*a/2 = -(9*a/2) by ring,Real.exp_neg]
  calc
    _ ≤ (2:ℝ)^n * ((2^(2*j) * (4/x)) / 2^(n+2*j)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (above_bound (2*j) hx.le).trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by norm_num) hx (by linarith)) (by positivity))
    _ = _ := by
      change _ = 4*x⁻¹
      rw [pow_add]
      field_simp

theorem increment_budget {j : ℕ} {a : ℝ} (ha : 1 ≤ a) (hj : 320*a ≤ (j:ℝ)) :
    2*(121/128:ℝ)^j ≤ Real.exp (-9*a/2) := by
  have h : (121/128:ℝ) ≤ Real.exp (-7/128) := by
    linarith only [Real.add_one_le_exp (-7/128)]
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  refine (mul_le_mul he (pow_le_pow_left₀ (by norm_num) h j)
    (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [ha,hj])

#print axioms above_bound
#print axioms increment_tail
#print axioms early_tail
end CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
end
