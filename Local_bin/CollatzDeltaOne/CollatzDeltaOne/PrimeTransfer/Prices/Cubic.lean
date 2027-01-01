import CollatzDeltaOne.PrimeTransfer.Prices.Grid

/-!
Interval certificates for one row of a grid block. All coefficients are signed
integers in the local step t. For degree m, the test multiplies the polynomial
by z^m and expands each z^(m-j) as (t + (z-t))^(m-j). Nonnegative coefficients
in this basis certify the entire integer interval, including both endpoints.
-/

namespace CollatzDeltaOne.PrimeTransfer.Prices.Blocks

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Cubic.ev (p : Cubic) (t : ℕ) : ℤ :=
  p.a + (t : ℤ) * (p.b + (t : ℤ) * (p.c + (t : ℤ) * p.d))

private def bern3 (a b c d z : ℤ) : Bool :=
  let b' := b * z
  let c' := c * z ^ 2
  let d' := d * z ^ 3
  (decide (0 ≤ a) &&
  (decide (0 ≤ 3 * a + b') &&
  (decide (0 ≤ 3 * a + 2 * b' + c') &&
  decide (0 ≤ a + b' + c' + d'))))

private theorem bern3_sound {a b c d z t : ℤ}
    (ok : bern3 a b c d z = true) (ht0 : 0 ≤ t) (ht : t ≤ z) :
    0 ≤ a + t * (b + t * (c + t * d)) := by
  simp only [bern3, Bool.and_eq_true, decide_eq_true_eq] at ok
  rcases ok with ⟨h0, h1, h2, h3⟩
  by_cases hz : z = 0
  · subst z
    have e0 : t = 0 := le_antisymm ht ht0
    subst t
    simpa using h0
  have hp : 0 < z := lt_of_le_of_ne (ht0.trans ht) (Ne.symm hz)
  have hw : 0 ≤ z - t := sub_nonneg.mpr ht
  have H : 0 ≤ z ^ 3 * (a + t * (b + t * (c + t * d))) := by
    rw [show z ^ 3 * (a + t * (b + t * (c + t * d))) =
          (a) * (t ^ 0 * (z - t) ^ 3) +
          (3 * a + (b * z)) * (t ^ 1 * (z - t) ^ 2) +
          (3 * a + 2 * (b * z) + (c * z ^ 2)) * (t ^ 2 * (z - t) ^ 1) +
          (a + (b * z) + (c * z ^ 2) + (d * z ^ 3)) * (t ^ 3 * (z - t) ^ 0) by ring]
    exact (add_nonneg (add_nonneg (add_nonneg (mul_nonneg h0 (mul_nonneg (pow_nonneg ht0 0) (pow_nonneg hw 3)))
      (mul_nonneg h1 (mul_nonneg (pow_nonneg ht0 1) (pow_nonneg hw 2))))
      (mul_nonneg h2 (mul_nonneg (pow_nonneg ht0 2) (pow_nonneg hw 1))))
      (mul_nonneg h3 (mul_nonneg (pow_nonneg ht0 3) (pow_nonneg hw 0))))
  by_contra hn
  exact (not_lt_of_ge H) (mul_neg_of_pos_of_neg (pow_pos hp 3) (lt_of_not_ge hn))

private def bern6 (a b c d e f g z : ℤ) : Bool :=
  let b' := b * z
  let c' := c * z ^ 2
  let d' := d * z ^ 3
  let e' := e * z ^ 4
  let f' := f * z ^ 5
  let g' := g * z ^ 6
  (decide (0 ≤ a) &&
  (decide (0 ≤ 6 * a + b') &&
  (decide (0 ≤ 15 * a + 5 * b' + c') &&
  (decide (0 ≤ 20 * a + 10 * b' + 4 * c' + d') &&
  (decide (0 ≤ 15 * a + 10 * b' + 6 * c' + 3 * d' + e') &&
  (decide (0 ≤ 6 * a + 5 * b' + 4 * c' + 3 * d' + 2 * e' + f') &&
  decide (0 ≤ a + b' + c' + d' + e' + f' + g')))))))

private theorem bern6_sound {a b c d e f g z t : ℤ}
    (ok : bern6 a b c d e f g z = true) (ht0 : 0 ≤ t) (ht : t ≤ z) :
    0 ≤ a + t * (b + t * (c + t * (d + t * (e + t * (f + t * g))))) := by
  simp only [bern6, Bool.and_eq_true, decide_eq_true_eq] at ok
  rcases ok with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  by_cases hz : z = 0
  · subst z
    have e0 : t = 0 := le_antisymm ht ht0
    subst t
    simpa using h0
  have hp : 0 < z := lt_of_le_of_ne (ht0.trans ht) (Ne.symm hz)
  have hw : 0 ≤ z - t := sub_nonneg.mpr ht
  have H : 0 ≤ z ^ 6 * (a + t * (b + t * (c + t * (d + t * (e + t * (f + t * g)))))) := by
    rw [show z ^ 6 * (a + t * (b + t * (c + t * (d + t * (e + t * (f + t * g)))))) =
          (a) * (t ^ 0 * (z - t) ^ 6) +
          (6 * a + (b * z)) * (t ^ 1 * (z - t) ^ 5) +
          (15 * a + 5 * (b * z) + (c * z ^ 2)) * (t ^ 2 * (z - t) ^ 4) +
          (20 * a + 10 * (b * z) + 4 * (c * z ^ 2) + (d * z ^ 3)) * (t ^ 3 * (z - t) ^ 3) +
          (15 * a + 10 * (b * z) + 6 * (c * z ^ 2) + 3 * (d * z ^ 3) + (e * z ^ 4)) * (t ^ 4 * (z - t) ^ 2) +
          (6 * a + 5 * (b * z) + 4 * (c * z ^ 2) + 3 * (d * z ^ 3) + 2 * (e * z ^ 4) + (f * z ^ 5)) * (t ^ 5 * (z - t) ^ 1) +
          (a + (b * z) + (c * z ^ 2) + (d * z ^ 3) + (e * z ^ 4) + (f * z ^ 5) + (g * z ^ 6)) * (t ^ 6 * (z - t) ^ 0) by ring]
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg h0 (mul_nonneg (pow_nonneg ht0 0) (pow_nonneg hw 6)))
      (mul_nonneg h1 (mul_nonneg (pow_nonneg ht0 1) (pow_nonneg hw 5))))
      (mul_nonneg h2 (mul_nonneg (pow_nonneg ht0 2) (pow_nonneg hw 4))))
      (mul_nonneg h3 (mul_nonneg (pow_nonneg ht0 3) (pow_nonneg hw 3))))
      (mul_nonneg h4 (mul_nonneg (pow_nonneg ht0 4) (pow_nonneg hw 2))))
      (mul_nonneg h5 (mul_nonneg (pow_nonneg ht0 5) (pow_nonneg hw 1))))
      (mul_nonneg h6 (mul_nonneg (pow_nonneg ht0 6) (pow_nonneg hw 0))))
  by_contra hn
  exact (not_lt_of_ge H) (mul_neg_of_pos_of_neg (pow_pos hp 6) (lt_of_not_ge hn))

private def positiveOn (p : Cubic) (h : ℕ) : Bool :=
  bern3 p.a p.b p.c p.d h

private theorem positiveAt {p : Cubic} {t h : ℕ}
    (ok : positiveOn p h = true) (ht : t ≤ h) : 0 ≤ p.ev t := by
  unfold positiveOn at ok
  exact bern3_sound ok (Nat.cast_nonneg t) (Nat.cast_le.mpr ht)

private def residual (v y : Cubic) : Cubic :=
  ⟨y.a - v.a - 262145 * (v.b + v.c + v.d),
   y.b - v.b - 262145 * (2 * v.c + 3 * v.d),
   y.c - v.c - 262145 * (3 * v.d),
   y.d - v.d⟩

private theorem residual_eq (v y : Cubic) (t : ℕ) :
    (residual v y).ev t = 262144 * v.ev t + y.ev t - 262145 * v.ev (t + 1) := by
  simp only [Cubic.ev, residual, Nat.cast_add, Nat.cast_one]
  ring

private def allZero (p : Cubic) : Bool :=
  decide (p.a = 0) && (decide (p.b = 0) && (decide (p.c = 0) && decide (p.d = 0)))

private theorem zeroAt {p : Cubic} (ok : allZero p = true) (t : ℕ) : p.ev t = 0 := by
  simp only [allZero, Bool.and_eq_true, decide_eq_true_eq] at ok
  rcases ok with ⟨ha, hb, hc, hd⟩
  simp [Cubic.ev, ha, hb, hc, hd]

private def slack (u l h : ℕ) (v f : Cubic) : Bool :=
  let a := f.a + 1
  let b := f.b
  let c := f.c
  let d := f.d
  let U : ℤ := u
  let L : ℤ := l
  bern6 (v.a * U - a * a * L)
    (v.b * U - 2 * a * b * L)
    (v.c * U - (2 * a * c + b * b) * L)
    (v.d * U - (2 * a * d + 2 * b * c) * L)
    (-((2 * b * d + c * c) * L))
    (-(2 * c * d * L))
    (-(d * d * L)) h

private theorem slackAt {u l h t : ℕ} {v f : Cubic}
    (ok : slack u l h v f = true) (ht : t ≤ h) :
    (f.ev t + 1)^2 * (l : ℤ) ≤ v.ev t * (u : ℤ) := by
  unfold slack at ok
  have H := bern6_sound ok (Nat.cast_nonneg t) (Nat.cast_le.mpr ht)
  rw [← sub_nonneg]
  convert H using 1
  unfold Cubic.ev
  ring

/-- A block advances by h steps. The endpoint value v(h) is passed to the next
block. The bid and both transition tests are needed only through h - 1. -/
def valid (u l h : ℕ) (v f y : Cubic) : Bool :=
  positiveOn v h &&
    (positiveOn f (h - 1) &&
      (positiveOn (residual v y) (h - 1) &&
        (allZero f || slack u l (h - 1) v f)))

theorem valid_end {u l h : ℕ} {v f y : Cubic}
    (ok : valid u l h v f y = true) : 0 ≤ v.ev h := by
  simp only [valid, Bool.and_eq_true] at ok
  exact positiveAt ok.1 le_rfl

theorem valid_at {u l h t : ℕ} {v f y : Cubic}
    (ok : valid u l h v f y = true) (ht : t < h) :
    0 ≤ v.ev t ∧ 0 ≤ f.ev t ∧
    262145 * v.ev (t+1) ≤ 262144 * v.ev t + y.ev t ∧
    (f.ev t = 0 ∨ (f.ev t + 1)^2 * (l:ℤ) ≤ v.ev t * (u:ℤ)) := by
  simp only [valid, Bool.and_eq_true, Bool.or_eq_true] at ok
  rcases ok with ⟨hv, hf, hr, hz⟩
  have ht' : t ≤ h - 1 := by omega
  have H := positiveAt hr ht'
  rw [residual_eq] at H
  refine ⟨positiveAt hv ht.le, positiveAt hf ht', sub_nonneg.mp H, ?_⟩
  rcases hz with hzero | hs
  · exact Or.inl (zeroAt hzero t)
  · exact Or.inr (slackAt hs ht')

end CollatzDeltaOne.PrimeTransfer.Prices.Blocks
