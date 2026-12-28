import FourierBase

/-! Local algebra of the two opposite orientations of a pair. -/
noncomputable section
namespace Peng.Fourier
open Finset

def q (x : ℕ → ℝ) (a b : ℕ) := Real.sqrt (x a) * v x b

theorem q_sq {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (a b : ℕ) :
    (q x a b)^2 = x a * (v x b)^2 := by
  rw [q,mul_pow,Real.sq_sqrt (hx a)]

theorem q_pos {x : ℕ → ℝ} {a b : ℕ} (hb : 1 ≤ b) (hxa : 0 < x a) (hxb : 0 < x b) :
    0 < q x a b := by
  unfold q v
  positivity

theorem ratio_swap (a b : ℕ) :
    ratio b a = 1 / ratio a b := by
  unfold ratio
  rw [one_div,inv_div]

theorem cubic_scale_sq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {x : ℕ → ℝ}
    (hx : ∀ i, 0 ≤ x i) :
    (cubic x a b / scale)^2 =
      demandSq (ratio a b) * (q x a b)^2 * (q x a (a+b))^2 := by
  have hp := scale_pos
  rw [q_sq hx,q_sq hx,v_sq,v_sq]
  unfold cubic kernel demandSq ratio
  rw [Nat.cast_add]
  field_simp
  ring

/-- Writing z=q'/q, this relation converts the incoming terms into one square. -/
theorem z_sq {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hxa : 0 < x a) (hxb : 0 < x b) :
    (ratio a b)^3 * (q x b a / q x a b)^2 * x b = x a := by
  rw [div_pow,q_sq hx,q_sq hx,v_sq,v_sq]
  unfold ratio
  field_simp

theorem z_log {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hxa : 0 < x a) (hxb : 0 < x b) :
    Real.log (ratio a b * (q x b a / q x a b)) = coord x b - coord x a := by
  have hr := ratio_pos ha hb
  have hz := div_pos (q_pos ha hxb hxa) (q_pos hb hxa hxb)
  have hy : 0 < y x b := by unfold y; positivity
  have e : (ratio a b * (q x b a / q x a b))^2 * y x b = y x a := by
    calc
      _ = (a:ℝ) * ((ratio a b)^3 * (q x b a / q x a b)^2 * x b) := by
        unfold y ratio
        field_simp
      _ = _ := by rw [z_sq hx ha hb hxa hxb]; rfl
  have e' := congrArg Real.log e
  rw [Real.log_mul (by positivity) hy.ne',Real.log_pow] at e'
  norm_num at e'
  unfold coord
  linarith only [e']

theorem z_corr {rows : Rows} {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hxa : 0 < x a) (hxb : 0 < x b) :
    corr rows x a b = q x a b * q x b a *
      F rows (Real.log (ratio a b)) (Real.log (ratio a b * (q x b a / q x a b))) := by
  rw [z_log hx ha hb hxa hxb,ratio,Real.log_div (by positivity) (by positivity)]
  unfold corr mass q
  ring

theorem square_le_sum {A B d : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd : d^2 ≤ A*B) : 2*d ≤ A+B := by
  by_contra! h
  have hh := pow_lt_pow_left₀ h (add_nonneg hA hB) (by decide : 2 ≠ (0:ℕ))
  nlinarith only [hh, hd, sq_nonneg (A-B)]

end Peng.Fourier
