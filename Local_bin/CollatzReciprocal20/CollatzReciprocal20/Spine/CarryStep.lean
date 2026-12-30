import CollatzReciprocal20.Spine.OneHit

/-!
The signed carries of BXM (31). The state (d+2,c) has one successor
(d+1,c*3^b) for each pair count b. An early exit from a zero run is
possible only on a double-one pair, and its carry has magnitude four.
-/

namespace CollatzRS20
set_option maxHeartbeats 8000000
variable {D : ℕ} [NeZero D]

theorem centered_half (a : ℕ) (x : ℕ × ℕ) :
    2 * (centered D a x).natAbs ≤ D := by
  have hv : phaseResidue D a x < D := by
    unfold phaseResidue
    exact ZMod.val_lt _
  dsimp only [centered]
  split <;> omega

/-- The signed quotient before reduction to an absolute size. -/
def phaseCarry (D a d c : ℕ) (b : Fin 3) : ℤ :=
  (4 * centered D a (d+1,c*3^b.val) -
    (3 : ℤ)^b.val * centered D a (d+2,c)) / (D : ℤ)

private theorem phaseCarry_divides (a d c : ℕ) (b : Fin 3) :
    (D : ℤ) ∣ 4 * centered D a (d+1,c*3^b.val) -
      (3 : ℤ)^b.val * centered D a (d+2,c) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_pow, centered_cast, centered_cast]
  try dsimp only
  rw [show 2*(d+2-1) = 2*d+2 by omega, show 2*(d+1-1) = 2*d by omega,
    pow_add (2:ℕ) (2*d) 2]
  push_cast
  ring

theorem phaseCarry_mul (a d c : ℕ) (b : Fin 3) :
    phaseCarry D a d c b * (D : ℤ) =
      4 * centered D a (d+1,c*3^b.val) - (3 : ℤ)^b.val * centered D a (d+2,c) :=
  Int.ediv_mul_cancel (phaseCarry_divides (D := D) a d c b)

/-- Signed recurrence, with no smallness condition on either phase. -/
theorem centered_step_carry (a d c : ℕ) (b : Fin 3) :
    4 * centered D a (d+1,c*3^b.val) =
      (3 : ℤ)^b.val * centered D a (d+2,c) + phaseCarry D a d c b * (D : ℤ) := by
  rw [phaseCarry_mul]
  ring

private theorem carry_size_aux (x y : ℤ) (b : Fin 3) (hy : 2*y.natAbs ≤ D) :
    (4*y - (3 : ℤ)^b.val*x).natAbs ≤ 2*D + 3^b.val*x.natAbs := by
  fin_cases b
  · change (4*y - 1*x).natAbs ≤ 2*D + 1*x.natAbs
    omega
  · change (4*y - 3*x).natAbs ≤ 2*D + 3*x.natAbs
    omega
  · change (4*y - 9*x).natAbs ≤ 2*D + 9*x.natAbs
    omega

theorem phaseCarry_size (a d c : ℕ) (b : Fin 3) :
    (phaseCarry D a d c b).natAbs * D ≤
      2*D + 3^b.val * (centered D a (d+2,c)).natAbs := by
  have he := congrArg Int.natAbs (phaseCarry_mul (D := D) a d c b)
  rw [Int.natAbs_mul] at he
  refine le_trans (le_of_eq he) ?_
  exact carry_size_aux (D := D) (centered D a (d+2,c))
    (centered D a (d+1,c*3^b.val)) b (centered_half (D := D) a (d+1,c*3^b.val))

theorem phaseCarry_abs_le (a d c : ℕ) (b : Fin 3) :
    (phaseCarry D a d c b).natAbs ≤ 6 := by
  have hx := centered_half (D := D) a (d+2,c)
  have he := phaseCarry_size (D := D) a d c b
  have hb : (3 : ℕ)^b.val ≤ 9 := by fin_cases b <;> decide
  have hu := Nat.mul_le_mul_right (centered D a (d+2,c)).natAbs hb
  have hd := NeZero.ne D
  by_contra! h
  have hl := Nat.mul_le_mul_right D (show 7 ≤ (phaseCarry D a d c b).natAbs by omega)
  omega

theorem phaseCarry_zero (a d c : ℕ) (b : Fin 3)
    (h₁ : middleHit D a (d+2,c) = 0)
    (h₂ : middleHit D a (d+1,c*3^b.val) = 0) :
    phaseCarry D a d c b = 0 := by
  simp [phaseCarry, centered_step a d c b h₁ h₂]

/-- Each nonzero carry must touch a hit, so it can be charged to one of
the two incident positions when summing along a path. -/
theorem phaseCarry_support (a d c : ℕ) (b : Fin 3) :
    (if phaseCarry D a d c b = 0 then 0 else 1) ≤
      middleHit D a (d+2,c) + middleHit D a (d+1,c*3^b.val) := by
  by_cases h₁ : middleHit D a (d+2,c) = 0
  · by_cases h₂ : middleHit D a (d+1,c*3^b.val) = 0
    · simp [phaseCarry_zero a d c b h₁ h₂]
    · split <;> omega
  · split <;> omega

/-- Cancellation of the odd modulus modulo four by the identity
(2k+1)(1-2k)+4k² = 1. -/
theorem phaseCarry_four_dvd (a d c : ℕ) (b : Fin 3) (hD : Odd D)
    (hx : (4 : ℤ) ∣ centered D a (d+2,c)) :
    (4 : ℤ) ∣ phaseCarry D a d c b := by
  have hd : (4 : ℤ) ∣ phaseCarry D a d c b * (D : ℤ) := by
    rw [phaseCarry_mul]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hx _)
  obtain ⟨z,hz⟩ := hd
  obtain ⟨k,hk⟩ := hD
  have hk' : (D : ℤ) = 2 * (k : ℤ) + 1 := by omega
  let m := phaseCarry D a d c b
  refine ⟨z * (1-2*(k : ℤ)) + m*(k : ℤ)^2, ?_⟩
  calc
    _ = (m * (D : ℤ)) * (1-2*(k : ℤ)) + 4 * (m*(k : ℤ)^2) := by
      change m = _
      rw [hk']
      ring
    _ = _ := by
      change m * (D : ℤ) = 4*z at hz
      rw [hz]
      ring

/-- At an early exit, even a singleton is impossible. The pair is 11,
the carry is ±4, and the incoming normalized phase has size at least 2/9. -/
theorem phaseCarry_early (a d c : ℕ) (b : Fin 3) (hD : Odd D)
    (hx : (4 : ℤ) ∣ centered D a (d+2,c)) (hm : phaseCarry D a d c b ≠ 0) :
    b.val = 2 ∧ (phaseCarry D a d c b).natAbs = 4 ∧
      2*D ≤ 9 * (centered D a (d+2,c)).natAbs := by
  have hd := NeZero.ne D
  have he := phaseCarry_size (D := D) a d c b
  have h4 : (phaseCarry D a d c b).natAbs = 4 := by
    obtain ⟨z,hz⟩ := phaseCarry_four_dvd a d c b hD hx
    have hu := phaseCarry_abs_le (D := D) a d c b
    omega
  rw [h4] at he
  have hb : b.val = 2 := by
    by_contra hn
    have hl : b.val ≤ 1 := by omega
    have hp : (3 : ℕ)^b.val ≤ 3 := Nat.pow_le_pow_right (by decide : 0 < 3) hl
    have hu := Nat.mul_le_mul_right (centered D a (d+2,c)).natAbs hp
    have hs := centered_half (D := D) a (d+2,c)
    omega
  refine ⟨hb,h4,?_⟩
  rw [hb, show (3 : ℕ)^2 = 9 by decide] at he
  omega

end CollatzRS20
