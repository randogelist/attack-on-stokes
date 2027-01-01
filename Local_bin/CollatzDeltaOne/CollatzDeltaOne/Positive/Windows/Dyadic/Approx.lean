import CollatzDeltaOne.Positive.Windows.Dyadic.Block
import CollatzDeltaOne.Positive.Windows.Dyadic.Parseval

/-!
Comparison of the ternary character with a dyadic character.
The signed error in the lifted numerator gives a small real phase
shift for every offset in a block of at most seventy bits.
-/

noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Dyadic
open Finset CollatzUniformPrefixBound
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

private theorem offset_bound {d : ℕ} (w : Word d) : offset w ≤ 4^d := by
  induction d with
  | zero => simp [offset]
  | succ d ih =>
    have hs : (3:ℕ)^wt (Fin.tail w) ≤ 4^d :=
      (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (wt_le (Fin.tail w))).trans
        (Nat.pow_le_pow_left (by decide : (3:ℕ) ≤ 4) d)
    have hb : (w 0).toNat ≤ 1 := by cases w 0 <;> decide
    rw [offset, pow_succ (4:ℕ) d]
    exact (Nat.add_le_add (Nat.mul_le_mul_left 2 (ih (Fin.tail w)))
      (Nat.mul_le_mul hs hb)).trans (by omega)

private def angleAt (N : ℕ) (m : ℤ) (a : ℕ) : ℝ :=
  2 * Real.pi * (a:ℝ) * (m:ℝ) / (N:ℝ)

private theorem character_angle {N : ℕ} [NeZero N] (m : ℤ) (a : ℕ) :
    ZMod.stdAddChar ((m : ZMod N) * (a : ZMod N)) =
      Complex.exp ((angleAt N m a : ℂ) * Complex.I) := by
  have hm : (m : ZMod N) * (a : ZMod N) = ((m * (a:ℤ) : ℤ) : ZMod N) := by
    rw [Int.cast_mul, Int.cast_natCast]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((m * (a:ℤ) : ℤ) : ℂ) / (N:ℂ) =
      (angleAt N m a : ℂ) * Complex.I := by
    unfold angleAt
    push_cast
    ring
  rw [hm, ZMod.stdAddChar_coe, harg]

private theorem angle_small {h d : ℕ} {a : ℕ} {x : ℤ}
    (hx : (2:ℤ)^200 * |x| ≤ 3^(h+1)) (hd : d ≤ 70) (ha : a ≤ 4^d) :
    |2 * Real.pi * (a:ℝ) * (x:ℝ) / ((2:ℝ)^d * 3^(h+1))| ≤ 1 / 2^41 := by
  have hx' : (2:ℝ)^200 * |(x:ℝ)| ≤ 3^(h+1) := by exact_mod_cast hx
  have ha' : (a:ℝ) ≤ 2^140 := by
    exact_mod_cast (ha.trans ((Nat.pow_le_pow_right (by decide : 0 < (4:ℕ)) hd).trans
      (by norm_num : (4:ℕ)^70 ≤ 2^140)))
  have hc : 2 * Real.pi * (a:ℝ) * 2^41 ≤ (2:ℝ)^200 := by
    calc
      _ ≤ 2 * (4:ℝ) * 2^140 * 2^41 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left Real.pi_lt_four.le (by norm_num))
            ha' (by positivity) (by norm_num)) (by positivity)
      _ ≤ _ := by norm_num
  rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (a:ℝ)),
    abs_of_pos (by positivity : 0 < (2:ℝ)^d * 3^(h+1)),
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ = (2 * Real.pi * (a:ℝ) * 2^41) * |(x:ℝ)| := by ring
    _ ≤ (2:ℝ)^200 * |(x:ℝ)| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    _ ≤ 3^(h+1) := hx'
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

private theorem entry_error {h d : ℕ} (u : Res h) (x v : ℤ)
    (he : (2:ℤ)^d * (u.val:ℤ) = x + v * 3^(h+1))
    (hx : (2:ℤ)^200 * |x| ≤ 3^(h+1)) (hd : d ≤ 70) (a : ℕ) (ha : a ≤ 4^d) :
    ‖ZMod.stdAddChar (u * (a : Res h)) -
      ZMod.stdAddChar ((v : ZMod (2^d)) * (a : ZMod (2^d)))‖ ≤ (1:ℝ) / 2^40 := by
  let θ := 2 * Real.pi * (a:ℝ) * (x:ℝ) / ((2:ℝ)^d * 3^(h+1))
  have he' : (2:ℝ)^d * (u.val:ℝ) = (x:ℝ) + (v:ℝ) * 3^(h+1) := by
    exact_mod_cast he
  have hu : (u.val:ℝ) = ((x:ℝ) + (v:ℝ) * 3^(h+1)) / 2^d := by
    rw [eq_div_iff (by positivity), mul_comm]
    exact he'
  have harg : angleAt (3^(h+1)) (u.val:ℤ) a = angleAt (2^d) v a + θ := by
    unfold angleAt θ
    push_cast
    rw [hu]
    field_simp <;> ring
  have hu' := character_angle (N := 3^(h+1)) (u.val:ℤ) a
  rw [Int.cast_natCast, ZMod.natCast_zmod_val, harg, Complex.ofReal_add,
    add_mul, Complex.exp_add] at hu'
  have hθ : ‖(θ:ℂ) * Complex.I‖ ≤ (1:ℝ) / 2^41 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact angle_small hx hd ha
  have hdiff (z t : ℂ) : z * t - z = z * (t - 1) := by ring
  rw [hu', character_angle (N := 2^d) v a, hdiff, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (Complex.norm_exp_sub_one_le (hθ.trans (by norm_num))).trans ?_
  exact (mul_le_mul_of_nonneg_left hθ (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)

theorem approx {h d : ℕ} (u : Res h) (x v : ℤ)
    (he : (2:ℤ)^d * (u.val:ℤ) = x + v * 3^(h+1))
    (hx : (2:ℤ)^200 * |x| ≤ 3^(h+1)) (hd : d ≤ 70) (k : ℕ) :
    ‖block h u d k‖ ≤ ‖model d (v : ZMod (2^d)) k‖ +
      ((slice d k).card : ℝ) / 2^40 := by
  have herr : ‖block h u d k - model d (v : ZMod (2^d)) k‖ ≤
      ((slice d k).card : ℝ) / 2^40 := by
    unfold block model
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _w ∈ slice d k, (1:ℝ) / 2^40 :=
        sum_le_sum (fun w _ => entry_error u x v he hx hd (offset w) (offset_bound w))
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hh := norm_sub_norm_le (block h u d k) (model d (v : ZMod (2^d)) k)
  linarith only [hh, herr]

end CollatzDeltaOne.Positive.Windows.Dyadic
end
