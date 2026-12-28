import CollatzNaturalClock.NaturalClosure.Spine.Reserve

namespace CollatzNaturalClock.BX106f

open CollatzNaturalClock.BX106

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Cubing lifts −1 by exactly one ternary digit and preserves the
    leading unit of the quotient. -/
theorem minus_lift (j : ℕ) :
    ∃ b : ℕ, b%3 = 1 ∧ (2:ℕ)^(3^j)+1 = 3^(j+1)*b := by
  induction j with
  | zero => exact ⟨1,rfl,rfl⟩
  | succ j ih =>
    obtain ⟨b,hb,he⟩ := ih
    let x := (2:ℕ)^(3^j)
    let t := 3^j*b
    have ht : x+1 = 3*t := by
      unfold x t
      rw [he,pow_succ' (3:ℕ) j,mul_assoc]
    have hpos : 1 ≤ t := by omega
    have hle : x ≤ 3*t^2 := by
      have hh := Nat.mul_le_mul_right t hpos
      rw [one_mul,← pow_two] at hh
      omega
    let q := 3*t^2 - x
    have hq : q%3=1 := by unfold q; omega
    have hq' : 3*q + 3*x = (x+1)^2 := by
      rw [← mul_add, show q+x = 3*t^2 from Nat.sub_add_cancel hle,ht]
      ring
    have hx : x^3+1 = (x+1)*(3*q) := by
      have hh := congrArg (fun y : ℕ => (x+1)*y) hq'
      linarith only [hh]
    refine ⟨b*q,?_,?_⟩
    · rw [Nat.mul_mod,hb,hq] <;> rfl
    · rw [pow_succ (3:ℕ) j,pow_mul (2:ℕ)]
      change x^3+1 = 3^(j+1+1)*(b*q)
      change x+1 = 3^(j+1)*b at he
      rw [hx,he,pow_succ (3:ℕ) (j+1)]
      ring

private theorem four_mod (s : ℕ) : (4:ℕ)^s % 3 = 1 := by
  induction s with
  | zero => rfl
  | succ s ih => rw [pow_succ,Nat.mul_mod,ih] <;> rfl

/-- Compare the two exponents after undoing 2s consecutive odd inputs.
    The reverse site is 4^s b − 1 when 2^e+1 = 3^(2s) b. -/
theorem extra_digit {s j : ℕ} (hj : 2*s = j+1) :
    (∃ b : ℕ, (2:ℕ)^(3^j)+1 = 3^(2*s)*b ∧ (4^s*b-1)%3 = 0) ∧
    (∃ b : ℕ, (2:ℕ)^(3^(j+1))+1 = 3^(2*s)*b ∧ (4^s*b-1)%3 = 2) := by
  obtain ⟨b,hb,he⟩ := minus_lift j
  obtain ⟨c,hc,hf⟩ := minus_lift (j+1)
  constructor
  · refine ⟨b,by rw [hj,he],?_⟩
    have ht : (4^s*b)%3 = 1 := by rw [Nat.mul_mod,four_mod,hb] <;> rfl
    omega
  · refine ⟨3*c,?_,?_⟩
    · rw [hj,hf,pow_succ (3:ℕ) (j+1),mul_assoc]
    · have hp : 0 < c := by omega
      have hh : 0 < 4^s*(3*c) := by positivity
      have ht : (4^s*(3*c))%3 = 0 := by
        rw [show 4^s*(3*c) = 3*(4^s*c) by ring]
        omega
      omega

private theorem power_large (n : ℕ) : n ≤ (2:ℕ)^n := by
  have hh : n < (2:ℕ)^n := by
    induction n with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      omega
  exact hh.le

theorem anchor_large {B j : ℕ} (hj : B+8 ≤ j) :
    32*cap B ≤ (2:ℕ)^(3^j) := by
  unfold cap
  calc
    _ ≤ 3^4 * 3^(B+4) := Nat.mul_le_mul_right _ (by decide)
    _ = 3^(4+(B+4)) := (pow_add _ _ _).symm
    _ ≤ 3^j := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := power_large _

set_option exponentiation.threshold 512 in
set_option maxRecDepth 4096 in
/-- At the first cut the entire class is known. The extra digit makes
    the site after the forced run a unit. This is a fixed-cut result. -/
theorem explicit_seed : Seed 256 (3^512) := by
  -- Keep the double power symbolic until the residue comparison is complete.
  have aux (j : ℕ) (hj : 2*256 = j+1) : Seed 256 (3^(j+1)) := by
    obtain ⟨v,_,_,hv,hs⟩ := seed_cylinder (K := 256) le_rfl
    obtain ⟨b,hb,_⟩ := (extra_digit (s := 256) (j := j) hj).2
    have hres := LongRun.minus_one (by positivity : 0 < (3:ℕ)^(2*256))
      (show 3^(2*256) ∣ (2:ℕ)^(3^(j+1))+1 from ⟨b,hb⟩)
    refine ⟨anchor_large (B := 264) (j := j+1) (by omega),?_⟩
    intro m d hm hd
    exact hs (3^(j+1)) m d (hres.trans hv.symm) hm hd
  exact aux 511 rfl

end CollatzNaturalClock.BX106f
