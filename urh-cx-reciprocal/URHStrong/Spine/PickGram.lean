import URHStrong.Spine.PickForm

/-! Schur reduction on real nodes in the right half-plane. -/

set_option autoImplicit false
noncomputable section
namespace URHStrong.PickProof

variable {n : ℕ}

def K (x w : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (1 - w i * w j) / (x i + x j)

theorem K_sym (x w : Fin n → ℝ) (i j : Fin n) : K x w i j = K x w j i := by
  unfold K
  rw [mul_comm (w i) (w j), add_comm (x i) (x j)]

theorem K_bound {x w : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hp : ps (K x w))
    (i : Fin n) : (w i)^2 ≤ 1 := by
  have hd : 0 < x i + x i := add_pos (hx i) (hx i)
  have hi := ps_diag hp i
  unfold K at hi
  have he := (le_div_iff₀ hd).mp hi
  linarith only [he]

theorem K_constant {x w : Fin (n+1) → ℝ} (hx : ∀ i, 0 < x i) (hp : ps (K x w))
    (ha : (w 0)^2 = 1) (i : Fin (n+1)) : w i = w 0 := by
  have he : K x w 0 0 = 0 := by rw [K, ← sq, ha, sub_self, zero_div]
  have z := ps_zero_row hp (K_sym x w) he i
  have hx' : 0 < x 0 + x i := add_pos (hx 0) (hx i)
  unfold K at z
  have h : 1 - w 0 * w i = 0 := (div_eq_zero_iff.mp z).resolve_right hx'.ne'
  have hn : w 0 ≠ 0 := by intro h0; rw [h0] at ha; norm_num at ha
  apply mul_left_cancel₀ hn
  linarith only [h, ha]

def reduce (a b : ℝ) := (b - a) / (1 - a*b)

theorem reduce_pos {a b : ℝ} (ha : a^2 < 1) (hb : b^2 ≤ 1) : 0 < 1-a*b := by
  nlinarith only [ha, hb, sq_nonneg (a-b)]

/-- The two coordinate denominators cancel together. The kernel denominator
is common to both sides and need not be cancelled. -/
theorem scaled_entry {p q : ℝ} (u v e f t : ℝ) (hp : p ≠ 0) (hq : q ≠ 0)
    (he : p*q - u*v = e*f) :
    (1 - (u/p)*(v/q))/t = e * p⁻¹ * (f/t) * q⁻¹ := by
  have h : 1 - (u/p)*(v/q) = e*f / (p*q) := by
    rw [div_mul_div_comm]
    apply (eq_div_iff (mul_ne_zero hp hq)).mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (mul_ne_zero hp hq)]
    exact he
  rw [h]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem K_reduce {x w : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hp : ps (K x w))
    {a : ℝ} (ha : a^2 < 1) :
    ps (K x (fun i => reduce a (w i))) := by
  let c : Fin n → ℝ := fun i => (1 - a * w i)⁻¹
  have he : K x (fun i => reduce a (w i)) =
      fun i j => (1-a^2) * c i * K x w i j * c j := by
    funext i j
    have hi := reduce_pos ha (K_bound hx hp i)
    have hj := reduce_pos ha (K_bound hx hp j)
    exact scaled_entry (w i-a) (w j-a) (1-a^2) (1-w i*w j) (x i+x j)
      hi.ne' hj.ne' (by ring)
  rw [he]
  exact ps_scale hp c _ (sub_nonneg.mpr ha.le)

/-- The normalized domain coordinate for a real point at distance a from the axis. -/
def ratio (a x : ℝ) := (x-a)/(x+a)

theorem ratio_ne {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (h : x ≠ a) :
    ratio a x ≠ 0 := div_ne_zero (sub_ne_zero.mpr h) (add_pos hx ha).ne'

private theorem schur_entry (a x y u v : ℝ) (ha : 0 < a) (hx : 0 < x)
    (hy : 0 < y) (hx' : x ≠ a) (hy' : y ≠ a) :
    (1 - (u / ratio a x) * (v / ratio a y)) / (x+y) =
      1 * (ratio a x)⁻¹ *
        ((1 - u*v) / (x+y) - (1/(a+x)) * (1/(a+y)) / (1/(a+a))) *
        (ratio a y)⁻¹ := by
  have h₁ := ratio_ne ha hx hx'
  have h₂ := ratio_ne ha hy hy'
  have hxy := add_pos hx hy
  have e : (1/(a+x)) * (1/(a+y)) / (1/(a+a)) =
      (1 - ratio a x * ratio a y) / (x+y) := by
    unfold ratio
    rw [add_comm a x, add_comm a y]
    field_simp <;> ring
  rw [e]
  field_simp <;> ring

def drop (x w : Fin (n+1) → ℝ) (i : Fin n) :=
  w i.succ / ratio (x 0) (x i.succ)

theorem K_drop {x w : Fin (n+1) → ℝ} (hx : ∀ i, 0 < x i) (hi : Function.Injective x)
    (hp : ps (K x w)) (hw : w 0 = 0) :
    ps (K (fun i : Fin n => x i.succ) (drop x w)) := by
  have h0 : K x w 0 0 ≠ 0 := by
    unfold K
    rw [hw, zero_mul, sub_zero]
    exact div_ne_zero one_ne_zero (add_pos (hx 0) (hx 0)).ne'
  have hs := ps_schur hp (K_sym x w) h0
  let c : Fin n → ℝ := fun i => (ratio (x 0) (x i.succ))⁻¹
  have ne (i : Fin n) : x i.succ ≠ x 0 :=
    fun e => Fin.succ_ne_zero i (hi e)
  have he : K (fun i : Fin n => x i.succ) (drop x w) =
      fun i j : Fin n => 1 * c i *
        (K x w i.succ j.succ - K x w 0 i.succ * K x w 0 j.succ / K x w 0 0) * c j := by
    funext i j
    simp only [K, drop, c, hw, zero_mul, sub_zero]
    exact schur_entry _ _ _ _ _ (hx 0) (hx i.succ) (hx j.succ) (ne i) (ne j)
  rw [he]
  exact ps_scale hs c 1 zero_le_one

end URHStrong.PickProof
end
