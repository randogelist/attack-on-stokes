import FrontierArchive.Reduced.ActualEquivalence

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace CollatzDaggerActual

private theorem C_even (n : Nat) : C (2 * n) = n := by
  simp [C, Nat.mul_comm]

private theorem C_odd (n : Nat) :
    C (2 * n + 1) = 3 * (2 * n + 1) + 1 := by
  simp [C, Nat.add_mod, Nat.mul_mod]

private theorem C_even_affine (a b t : Nat) :
    C ((2 * a) * t + 2 * b) = a * t + b := by
  have h : (2 * a) * t + 2 * b = 2 * (a * t + b) := by
    simp only [Nat.mul_add, Nat.mul_assoc]
  rw [h, C_even]

private theorem C_odd_affine (a b t : Nat) :
    C ((2 * a) * t + (2 * b + 1)) = (6 * a) * t + (6 * b + 4) := by
  have h : (2 * a) * t + (2 * b + 1) = 2 * (a * t + b) + 1 := by
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  rw [h, C_odd]
  simp [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]

/-- The ordinary, unaccelerated Collatz map has this exact eight-step block. -/
theorem block_holds : BlockIdentity := by
  intro t
  have h0 : C (32 * t + 23) = 96 * t + 70 := C_odd_affine 16 11 t
  have h1 : C (96 * t + 70) = 48 * t + 35 := C_even_affine 48 35 t
  have h2 : C (48 * t + 35) = 144 * t + 106 := C_odd_affine 24 17 t
  have h3 : C (144 * t + 106) = 72 * t + 53 := C_even_affine 72 53 t
  have h4 : C (72 * t + 53) = 216 * t + 160 := C_odd_affine 36 26 t
  have h5 : C (216 * t + 160) = 108 * t + 80 := C_even_affine 108 80 t
  have h6 : C (108 * t + 80) = 54 * t + 40 := C_even_affine 54 40 t
  have h7 : C (54 * t + 40) = 27 * t + 20 := C_even_affine 27 20 t
  change C (C (C (C (C (C (C (C (32 * t + 23)))))))) = 27 * t + 20
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-- Fixed ordinary-step counts for the 21 base inputs 32*t+23, t <= 20. -/
def prefixSteps (t : Fin 21) : Nat :=
  match t.val with
  | 0 => 15
  | 1 => 112
  | 2 => 30
  | 3 => 33
  | 4 => 15
  | 5 => 93
  | 6 => 101
  | 7 => 47
  | 8 => 42
  | 9 => 86
  | 10 => 125
  | 11 => 45
  | 12 => 40
  | 13 => 53
  | 14 => 128
  | 15 => 66
  | 16 => 22
  | 17 => 61
  | 18 => 118
  | 19 => 38
  | _ => 25

/-- Every finite certificate is checked by Lean's kernel reduction. -/
theorem prefix_certificate :
    ∀ t : Fin 21, iter (prefixSteps t) (S t.val) = 1 := by
  decide

theorem prefix_holds : InitialSegment := by
  intro t ht
  let u : Fin 21 := ⟨t, Nat.lt_succ_of_le ht⟩
  exact ⟨prefixSteps u, prefix_certificate u⟩

end CollatzDaggerActual
