import CollatzDeltaOne.CountRoutes.Native.Cubic.Spine.Reach

/-! Block parameters, with the two changes of base performed on small
integers. No power having a path length as exponent is evaluated. -/
namespace CollatzDeltaOne.CountRoutes.Native.Cubic
open CollatzDeltaOne.Positive CollatzAP
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4000

def scale : ℕ := 65922811458049830310
def blocks : ℕ := 7516998533
def bits : ℕ := 27799708550
def power : ℕ := 65922811483106492117
def cap : ℕ := 3^power + 3
def steps : ℕ := width scale bits blocks + 4*3^scale

private theorem combine {x y a b c d : ℕ} (u : ℕ)
    (h : x^a ≤ y^b) (h' : x^c ≤ y^d) :
    x^(a*u+c) ≤ y^(b*u+d) := by
  rw [pow_add x, pow_add y, pow_mul x, pow_mul y]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h _) h'

set_option exponentiation.threshold 60000 in
theorem radix_bounds :
    (3:ℕ)^17539663246 ≤ 2^bits ∧ (2:ℕ)^bits ≤ 3^17539663269 := by
  constructor
  · exact combine 1124265 (by decide +kernel : (3:ℕ)^15601 ≤ 2^24727)
      (by decide +kernel : (3:ℕ)^4981 ≤ 2^7895)
  · exact combine 550402 (by decide +kernel : (2:ℕ)^50508 ≤ 3^31867)
      (by decide +kernel : (2:ℕ)^4334 ≤ 3^2735)

private theorem sufficient {s h j b : ℕ} (hb : (3:ℕ)^j ≤ 2^b)
    (he : 2*s-1 ≤ (4+j)*h) : (3:ℕ)^(2*s-1) ≤ (radix b)^h := by
  refine (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) he).trans ?_
  rw [pow_mul, pow_add (3:ℕ) 4 j]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 81 hb) _

private theorem narrow {s h a b : ℕ} (hs : 0 < s) (hb : (2:ℕ)^b ≤ 3^a) :
    width s b h + 4*3^s < 3^(s+h+a+5) := by
  have he : 3*K s = 2*3^s := by
    unfold K
    rw [show 3*(2*3^(s-1)) = 2*(3*3^(s-1)) by ring, ← pow_succ', Nat.sub_add_cancel hs]
  have hc : 2 ≤ 81*3^a := by
    have hu := Nat.le_mul_of_pos_right 81 (pow_pos (by decide : 0 < (3:ℕ)) a)
    omega
  have hw : slots b h + 2 ≤ 3^h * (81*3^a) := by
    have h₁ : radix b ≤ 81*3^a := Nat.mul_le_mul_left _ hb
    refine (Nat.add_le_add (Nat.mul_le_mul_left (3^h-1) h₁) hc).trans_eq ?_
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (pow_pos (by decide : 0 < (3:ℕ)) h)]
  unfold width
  rw [he]
  calc
    _ = 2*3^s*(slots b h+2) := by ring
    _ ≤ 2*3^s*(3^h*(81*3^a)) := Nat.mul_le_mul_left _ hw
    _ = 162*3^(s+h+a) := by rw [pow_add (3:ℕ) (s+h) a, pow_add (3:ℕ) s h]; ring
    _ < 3^(s+h+a+5) := by
      rw [pow_add (3:ℕ) (s+h+a) 5, Nat.mul_comm ((3:ℕ)^(s+h+a)) (3^5)]
      exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)

theorem steps_lt : steps < 3^power :=
  narrow (s := scale) (h := blocks) (by decide) radix_bounds.2

theorem all_classes (y : ℕ) :
    ∃ z, z ≡ y [MOD 3^197768434344081496797] ∧ ∃ k < steps, orbit k z = 4 :=
  reach (s := scale) (b := bits) (h := blocks) (by decide) (by decide)
    (by decide +kernel) (sufficient (s := scale) (h := blocks) radix_bounds.1 (by decide +kernel)) y

end CollatzDeltaOne.CountRoutes.Native.Cubic
