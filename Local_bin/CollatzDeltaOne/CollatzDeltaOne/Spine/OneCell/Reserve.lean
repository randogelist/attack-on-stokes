import CollatzDeltaOne.MassCriterion

/-! Cancel the full common power of two before comparing a prefix.
Only the small scalar identity uses field arithmetic. -/
namespace CollatzDeltaOne.OneCell
set_option autoImplicit false

/-- The projection carries its equality proof. Keeping the implementation
opaque prevents conversion from attempting to compute a closed power. -/
opaque heldNat (n : ℕ) : {v : ℕ // v = n} := ⟨n,rfl⟩

noncomputable def cutNum : ℕ := (heldNat (11 * 3^(2^74 + 2 : ℕ))).val
noncomputable def cutDen : ℕ := (heldNat (125 * 2^(Q * (2*L - 1) + 4))).val

theorem cutNum_eq : cutNum = 11 * 3^(2^74 + 2 : ℕ) :=
  (heldNat (11 * 3^(2^74 + 2 : ℕ))).property

theorem cutDen_eq : cutDen = 125 * 2^(Q * (2*L - 1) + 4) :=
  (heldNat (125 * 2^(Q * (2*L - 1) + 4))).property

private theorem factor_pos (z a b n : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hz : z = a * b^n) : 0 < z := by
  rw [hz]
  exact Nat.mul_pos ha (pow_pos hb n)

theorem cutNum_pos : 0 < cutNum :=
  factor_pos cutNum 11 3 (2^74 + 2) (by decide) (by decide) cutNum_eq

theorem cutDen_pos : 0 < cutDen :=
  factor_pos cutDen 125 2 (Q * (2*L - 1) + 4) (by decide) (by decide) cutDen_eq

theorem split_four_nat (q l : ℕ) (hl : 0 < l) :
    (4:ℕ)^(q*l) = 2^q * 2^(q*(2*l - 1)) := by
  have he : q + q*(2*l - 1) = 2*(q*l) := by
    calc
      _ = q * (1 + (2*l - 1)) := by rw [mul_add, mul_one]
      _ = q * (2*l) := by rw [show 1 + (2*l - 1) = 2*l by omega]
      _ = _ := mul_left_comm _ _ _
  rw [← pow_add, he, pow_mul (2:ℕ) 2 (q*l), show (2:ℕ)^2 = 4 by decide]

private theorem cancel_scaled (a b c : ℚ) (ha : 0 < a) (hc : 0 < c) :
    99 / 1000 * ((a * b) / (a * c)) =
      2 * ((11 * (b * 3^2)) / (125 * (c * 2^4))) := by
  field_simp
  <;> ring

private theorem reserve_factors (q l n a b : ℕ) (hl : 0 < l) (hn : l^q = 3^n)
    (ha : a = 11 * 3^(n+2)) (hb' : b = 125 * 2^(q*(2*l - 1)+4)) :
    rationalReserve q l = 2 * ((a : ℚ) / (b : ℚ)) := by
  rw [ha,hb']
  have hb : (l:ℚ)^q = 3^n := by exact_mod_cast hn
  have h4 : (4:ℚ)^(q*l) = 2^q * 2^(q*(2*l - 1)) := by
    exact_mod_cast split_four_nat q l hl
  unfold rationalReserve
  push_cast
  rw [mul_pow, h4, hb, pow_add (3:ℚ) n 2, pow_add (2:ℚ) (q*(2*l - 1)) 4]
  exact cancel_scaled (2^q) (3^n) (2^(q*(2*l - 1))) (by positivity) (by positivity)

private theorem combine_threes (l q e n : ℕ) (hl : l = 3^e) (hn : e*q = n) :
    l^q = 3^n := by
  rw [hl,← pow_mul,hn]

theorem ternary_power : L^Q = 3^(2^74 : ℕ) :=
  combine_threes L Q (2^34) (2^74) rfl (by unfold Q; decide)

theorem reserve_reduced :
    rationalReserve Q L = 2 * ((cutNum : ℚ) / (cutDen : ℚ)) :=
  reserve_factors Q L (2^74) cutNum cutDen
    (pow_pos (by decide : 0 < (3:ℕ)) (2^34 : ℕ)) ternary_power cutNum_eq cutDen_eq

end CollatzDeltaOne.OneCell
