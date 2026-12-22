import URHConditional.Spine.Grid
import Mathlib

/-! FRONTIER10A · C10. Exact rational atoms for the existing grid.
The finite test keeps the signed sample and excludes the empty grid. -/

set_option autoImplicit false
namespace URHConditional.FRONTIER10A

structure Atom where
  t : ℚ
  w : ℚ
  deriving DecidableEq, Repr

def admissible (a : Atom) : Prop :=
  0 ≤ a.t ∧ a.t ≤ 1 ∧ 0 ≤ a.w

def axis (i : ℕ) : ℚ := 11 + 2 * (i : ℚ)

def denom (t : ℚ) (i : ℕ) : ℚ :=
  121 + 4 * (i : ℚ) * (11 + (i : ℚ)) * t

/-- This is x/(1+(x²-1)t) with x = (11+2i)/11. -/
def profile (t : ℚ) (i : ℕ) : ℚ := 11 * axis i / denom t i

def leftFeature (t : ℚ) (i : ℕ) : ℚ := 11 / denom t i
def rightFeature (t : ℚ) (i : ℕ) : ℚ := axis i / denom t i

def signal : List Atom → ℕ → ℚ
  | [], _ => 0
  | a :: xs, i => a.w * profile a.t i + signal xs i

def Fit (c : Code) (m : ℕ) (xs : List Atom) : Prop :=
  0 < m ∧ xs.length ≤ m ∧ (∀ a ∈ xs, admissible a) ∧
  ∀ i : Fin m, |sample c m i.val - signal xs i.val| ≤ 2 / (m : ℚ)^3

instance (c : Code) (m : ℕ) (xs : List Atom) : Decidable (Fit c m xs) := by
  unfold Fit admissible
  infer_instance

def check (c : Code) (m : ℕ) (xs : List Atom) : Bool := decide (Fit c m xs)

theorem check_iff (c : Code) (m : ℕ) (xs : List Atom) :
    check c m xs = true ↔ Fit c m xs := by
  simp [check]

theorem denom_pos (t : ℚ) (ht : 0 ≤ t) (i : ℕ) : 0 < denom t i := by
  unfold denom
  positivity

theorem profile_eq (t : ℚ) (ht : 0 ≤ t) (i : ℕ) :
    profile t i = (axis i / 11) / (1 + ((axis i / 11)^2 - 1) * t) := by
  have hh : 1 + ((axis i / 11)^2 - 1) * t = denom t i / 121 := by
    unfold axis denom
    ring
  rw [hh]
  unfold profile
  have hd := denom_pos t ht i
  field_simp <;> ring

/-- The factor 22 corresponds to unnormalized rational features. -/
theorem atom_identity (t : ℚ) (ht : 0 ≤ t) (i j : ℕ) :
    (profile t i + profile t j) / (11 + (i : ℚ) + (j : ℚ)) =
      22 * ((1-t) * leftFeature t i * leftFeature t j +
        t * rightFeature t i * rightFeature t j) := by
  have hi := denom_pos t ht i
  have hj := denom_pos t ht j
  have hd : (0 : ℚ) < 11 + (i : ℚ) + (j : ℚ) := by positivity
  unfold profile leftFeature rightFeature
  field_simp <;> simp only [axis, denom] <;> ring

/-- Quadratic form of a separable rank-one kernel. -/
private theorem outer_sum {m : ℕ} (u : Fin m → ℚ) (a : ℚ) :
    (∑ i : Fin m, ∑ j : Fin m, a * u i * u j) =
      a * (∑ i : Fin m, u i)^2 := by
  have left : a * (∑ i, u i) = ∑ i, a * u i := by rw [Finset.mul_sum]
  rw [pow_two, ← mul_assoc, left, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

def energy {m : ℕ} (v : Fin m → ℚ) (f : ℕ → ℚ) : ℚ :=
  ∑ i : Fin m, ∑ j : Fin m, v i *
    ((f i.val + f j.val) / (11 + (i.val : ℚ) + (j.val : ℚ))) * v j

theorem energy_cons {m : ℕ} (v : Fin m → ℚ) (a : Atom)
    (ht : 0 ≤ a.t) (xs : List Atom) :
    energy v (signal (a :: xs)) =
      (22 * a.w * (1-a.t)) * (∑ i : Fin m, v i * leftFeature a.t i.val)^2 +
      (22 * a.w * a.t) * (∑ i : Fin m, v i * rightFeature a.t i.val)^2 +
      energy v (signal xs) := by
  let l : Fin m → ℚ := fun i => v i * leftFeature a.t i.val
  let r : Fin m → ℚ := fun i => v i * rightFeature a.t i.val
  have entry (i j : Fin m) :
      v i * ((signal (a :: xs) i.val + signal (a :: xs) j.val) /
        (11 + (i.val : ℚ) + (j.val : ℚ))) * v j =
      22 * a.w * (1-a.t) * l i * l j + 22 * a.w * a.t * r i * r j +
      v i * ((signal xs i.val + signal xs j.val) /
        (11 + (i.val : ℚ) + (j.val : ℚ))) * v j := by
    have hsplit : signal (a :: xs) i.val + signal (a :: xs) j.val =
        a.w * (profile a.t i.val + profile a.t j.val) +
        (signal xs i.val + signal xs j.val) := by
      simp only [signal]
      ring
    rw [hsplit, add_div, mul_div_assoc, atom_identity a.t ht i.val j.val]
    dsimp only [l, r]
    ring
  unfold energy
  change _ = 22 * a.w * (1-a.t) * (∑ i, l i)^2 +
    22 * a.w * a.t * (∑ i, r i)^2 + _
  rw [← outer_sum l, ← outer_sum r]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => entry i j

theorem energy_nonneg {m : ℕ} (v : Fin m → ℚ) (xs : List Atom)
    (hxs : ∀ a ∈ xs, admissible a) :
    0 ≤ energy v (signal xs) := by
  induction xs with
  | nil => simp [energy, signal]
  | cons a xs ih =>
      obtain ⟨hl, hu, hw⟩ := hxs a (by simp)
      have hn := ih (fun z hz => hxs z (by simp [hz]))
      rw [energy_cons v a hl xs]
      have hp : 0 ≤ 1 - a.t := sub_nonneg.mpr hu
      exact add_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hw) hp) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hw) hl) (sq_nonneg _))) hn

end URHConditional.FRONTIER10A
