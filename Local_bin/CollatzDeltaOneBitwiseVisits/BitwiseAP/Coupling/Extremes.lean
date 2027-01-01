-- Adapted from Rahil Banthia, copyright 2026, Apache-2.0.
-- Lean 4.33 extraction with local namespaces. See THIRD_PARTY/BitwiseAP.txt.
module

public import BitwiseAP.Coupling.Particles

@[expose] public section
namespace BitwiseAP.Fuse.Steering

def offset (k : ℕ) (l h : Pt) : ℤ := (h.2 : ℤ) - 3 ^ k * l.2

/-- When both branches have the same parity, the lift contributions
cancel in the signed offset since the count gap is k. -/
private theorem offset_step {l h : Pt} {k b a : ℕ} (hk : h.1 = l.1 + k)
    (hl : lift l b % 2 = a) (hh : lift h b % 2 = a) :
    2 * offset k (adv b l) (adv b h) =
      (3 : ℤ) ^ a * offset k l h + a - (3 : ℤ) ^ k * a := by
  have aux (p : Pt) (hp : lift p b % 2 = a) :
      2 * ((adv b p).2 : ℤ) = 3 ^ a * (lift p b : ℤ) + a := by
    have hs := adv_state p b
    rw [hp] at hs
    exact_mod_cast hs
  unfold offset
  rw [mul_sub, aux h hh, mul_left_comm (2 : ℤ) (3 ^ k), aux l hl]
  simp only [lift, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hk, pow_add]
  ring

end BitwiseAP.Fuse.Steering
end
