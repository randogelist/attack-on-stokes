import CollatzDeltaOne.Spine.OneCell.CrossProduct
import CollatzDeltaOne.Spine.OneCell.Seed

/-! Integer proof of the whole initial range. Only the single start 1
is needed. No iteration of the harmonic sum or of an orbit is required. -/
namespace CollatzDeltaOne.OneCell
set_option autoImplicit false

private theorem cancel_common (q l X : ℕ) (hl : 0 < l)
    (hr : (2 * l)^q * X ≤ 5 * 4^(q*l)) :
    l^q * X ≤ 5 * 2^(q*(2*l - 1)) := by
  rw [mul_pow,split_four_nat q l hl,mul_assoc ((2:ℕ)^q) (l^q) X,
      mul_left_comm 5 (2^q) (2^(q*(2*l - 1)))] at hr
  exact le_of_mul_le_mul_left hr (pow_pos (by decide : 0 < (2:ℕ)) q)

/-- After cancellation the scalar comparison is 1980 < 2000. -/
private theorem scalar_margin (u v X : ℕ) (hv : 0 < v) (hr : u*X ≤ 5*v) :
    4 * (11 * (u * 9)) * X < 125 * (v * 16) := by
  calc
    _ = 396 * (u*X) := by ring
    _ ≤ 396 * (5*v) := Nat.mul_le_mul_left 396 hr
    _ = 1980 * v := by rw [← mul_assoc]
    _ < 2000 * v := Nat.mul_lt_mul_of_pos_right (by decide) hv
    _ = _ := by ring

private theorem margin_aux (q l n X a b : ℕ) (hl : 0 < l) (hn : l^q = 3^n)
    (ha : a = 11 * 3^(n+2)) (hb : b = 125 * 2^(q*(2*l - 1)+4))
    (hr : (2 * l)^q * X ≤ 5 * 4^(q*l)) :
    4 * a * X < b := by
  rw [ha,hb]
  have hc := cancel_common q l X hl hr
  rw [hn] at hc
  rw [pow_add (3:ℕ) n 2, pow_add (2:ℕ) (q*(2*l - 1)) 4]
  exact scalar_margin (3^n) (2^(q*(2*l - 1))) X
    (pow_pos (by decide : 0 < (2:ℕ)) _) hc

theorem initial_margin {X : ℕ} (hr : (2 * L)^Q * X ≤ 5 * 4^(Q*L)) :
    4 * cutNum * X < cutDen :=
  margin_aux Q L (2^74) X cutNum cutDen (pow_pos (by decide : 0 < (3:ℕ)) (2^34 : ℕ))
    ternary_power cutNum_eq cutDen_eq hr

private theorem one_hit_suffices (a b u v X c : ℕ)
    (hv : 0 < v) (hu : v ≤ 4*u) (hc : 1 ≤ c) (h : 4*a*X < b) :
    a * (v*X) < (u*c) * b := by
  have up : 0 < u := by omega
  calc
    _ ≤ a * ((4*u)*X) := Nat.mul_le_mul_left a (Nat.mul_le_mul_right X hu)
    _ = u * (4*a*X) := by ac_rfl
    _ < u*b := Nat.mul_lt_mul_of_pos_left h up
    _ ≤ (u*c)*b := Nat.mul_le_mul_right b
      ((mul_one u).symm.le.trans (Nat.mul_le_mul_left u hc))

theorem initial_any_time (m X T : ℕ) (hm : 0 < m) (hx : 0 < X)
    (hr : (2 * L)^Q * X ≤ 5 * 4^(Q*L)) :
    prefixCheck (rationalReserve Q L) m X T = true := by
  have hc : 1 ≤ (witnessed X T).card := by
    apply Finset.card_pos.mpr
    exact ⟨1, (mem_witnessed X T 1).mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl,hx⟩,0,Finset.mem_range.mpr (Nat.succ_pos T),rfl⟩⟩
  exact (check_nat_iff hm hx T).mpr (one_hit_suffices cutNum cutDen
    (upperNum m) (upperDen m) X _ (upperDen_pos hm) (upper_quarter hm)
    hc (initial_margin hr))

theorem initial_test (m X : ℕ) (hm : 0 < m) (hx : 0 < X)
    (hr : (2 * L)^Q * X ≤ 5 * 4^(Q*L)) :
    prefixCheck (rationalReserve Q L) m X 0 = true :=
  initial_any_time m X 0 hm hx hr

private theorem linear_power (l : ℕ) : 2 * l ≤ 2 ^ l := by
  induction l with
  | zero => decide
  | succ l ih =>
    rw [pow_succ]
    by_cases hl : l = 0
    · subst l
      decide
    · omega

private theorem initial_range_aux (q l X : ℕ) (h : X ≤ 5 * 2^(q*l)) :
    (2 * l)^q * X ≤ 5 * 4^(q*l) := by
  have hp : (2 * l)^q ≤ 2^(q*l) := by
    rw [Nat.mul_comm q l, pow_mul]
    exact Nat.pow_le_pow_left (linear_power l) q
  calc
    _ ≤ 2^(q*l) * (5 * 2^(q*l)) := Nat.mul_le_mul hp h
    _ = 5 * (2^(q*l) * 2^(q*l)) := mul_left_comm _ _ _
    _ = 5 * 4^(q*l) := by
      rw [← pow_add, ← two_mul, pow_mul, show (2 : ℕ)^2 = 4 by decide]

theorem initial_range (X : ℕ) (h : X ≤ 5 * 2^(Q*L)) :
    (2 * L)^Q * X ≤ 5 * 4^(Q*L) :=
  initial_range_aux Q L X h

theorem initial_dyadic (m X : ℕ) (hm : 0 < m) (hx : 0 < X) (h : X ≤ 5 * 2^(Q*L)) :
    prefixCheck (rationalReserve Q L) m X 0 = true :=
  initial_test m X hm hx (initial_range X h)

end CollatzDeltaOne.OneCell
