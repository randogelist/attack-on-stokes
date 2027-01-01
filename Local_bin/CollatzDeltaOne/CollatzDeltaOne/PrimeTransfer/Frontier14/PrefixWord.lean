import CollatzDeltaOne.Spine.Cut

/-!
Inverse words at a prefix stop. For a forward segment from x to y,
the bit nearest the source y comes first. The affine offset below
is normalized by the full power of two in the denominator.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Frontier14.Prefix
open CollatzAP
set_option autoImplicit false
set_option maxHeartbeats 1600000

def invWord (x : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => (orbit n x % 2) :: invWord x n

theorem invWord_zero (x : ℕ) : invWord x 0 = [] := rfl

theorem invWord_succ (x n : ℕ) :
    invWord x (n+1) = (orbit n x % 2) :: invWord x n := rfl

theorem invWord_length (x n : ℕ) : (invWord x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [invWord_succ, List.length_cons, ih]

theorem invWord_add (x a b : ℕ) :
    invWord x (a+b) = invWord (orbit b x) a ++ invWord x b := by
  induction a with
  | zero => rw [Nat.zero_add, invWord_zero, List.nil_append]
  | succ a ih =>
    rw [Nat.succ_add, invWord_succ, orbit_add, ih, invWord_succ, List.cons_append]

def Binary (w : List ℕ) : Prop := ∀ b ∈ w, b ≤ 1

theorem invWord_binary (x n : ℕ) : Binary (invWord x n) := by
  induction n with
  | zero => simp [Binary, invWord_zero]
  | succ n ih =>
    intro b hb
    rw [invWord_succ, List.mem_cons] at hb
    rcases hb with rfl | hb
    · omega
    · exact ih b hb

def marks (w : List ℕ) : ℕ := w.sum

theorem marks_nil : marks [] = 0 := rfl

theorem marks_cons (b : ℕ) (w : List ℕ) : marks (b :: w) = b + marks w := by
  simp only [marks, List.sum_cons]

theorem marks_append (u v : List ℕ) : marks (u ++ v) = marks u + marks v := by
  simp only [marks, List.sum_append]

theorem invWord_marks (x n : ℕ) :
    marks (invWord x (n+1)) = marks (invWord x n) + orbit n x % 2 := by
  rw [invWord_succ, marks_cons, Nat.add_comm]

def weight (w : List ℕ) : ℝ := 3^(marks w) / 2^w.length

theorem weight_pos (w : List ℕ) : 0 < weight w := by
  unfold weight
  positivity

theorem weight_nonneg (w : List ℕ) : 0 ≤ weight w := (weight_pos w).le

theorem weight_nil : weight [] = 1 := by simp [weight, marks_nil]

theorem weight_cons (b : ℕ) (w : List ℕ) :
    weight (b :: w) = 3^b * weight w / 2 := by
  unfold weight
  rw [marks_cons, List.length_cons, pow_add, pow_succ (2:ℝ) w.length,
    ← div_div, mul_div_assoc]

def offset : List ℕ → ℝ
  | [] => 0
  | b :: w => (3^b * offset w + (b:ℝ)) / 2

theorem offset_nil : offset [] = 0 := rfl

theorem offset_nonneg (w : List ℕ) : 0 ≤ offset w := by
  induction w with
  | nil => exact le_rfl
  | cons b w ih =>
    rw [offset]
    positivity

/-- An even step halves the translation. A mark sends it to
(3t+1)/2. The worst translation has all marks adjacent to the source. -/
theorem offset_bound {w : List ℕ} (hw : Binary w) :
    offset w ≤ (3/2:ℝ)^marks w - 1 := by
  induction w with
  | nil => simp [offset_nil, marks_nil]
  | cons b w ih =>
    have hb := hw b (by simp)
    have h := ih (fun a ha => hw a (List.mem_cons_of_mem _ ha))
    rw [offset, marks_cons, pow_add]
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · rw [pow_zero, pow_zero, Nat.cast_zero]
      linarith only [h, offset_nonneg w]
    · rw [pow_one, pow_one, Nat.cast_one]
      linarith only [h]

theorem offset_le {w : List ℕ} (hw : Binary w) : offset w ≤ 2^marks w - 1 :=
  (offset_bound hw).trans (sub_le_sub
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/2) (by norm_num : (3/2:ℝ) ≤ 2) _) le_rfl)

private theorem step_affine (z : ℕ) :
    (H z : ℝ) = (3^(z % 2) * (z:ℝ) + ((z % 2 : ℕ):ℝ)) / 2 := by
  have he : H z * 2 = 3^(z % 2) * z + z % 2 := by
    rcases (show z % 2 = 0 ∨ z % 2 = 1 by omega) with h | h
    · rw [H, if_pos h, h, pow_zero, one_mul]
      omega
    · rw [H, if_neg (by omega : z % 2 ≠ 0), h, pow_one]
      omega
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
  exact_mod_cast he

theorem affine (x n : ℕ) :
    (orbit n x : ℝ) = weight (invWord x n) * (x:ℝ) + offset (invWord x n) := by
  induction n with
  | zero => simp [invWord_zero, weight_nil, offset_nil]
  | succ n ih =>
    rw [orbit_succ, step_affine, ih, invWord_succ, weight_cons, offset]
    ring

theorem payment_upper (x n : ℕ) :
    (orbit n x : ℝ) ≤ weight (invWord x n) * (x:ℝ) + (2^marks (invWord x n) - 1) := by
  rw [affine]
  exact add_le_add le_rfl (offset_le (invWord_binary x n))

/-- Identification with the exact exponents already used by the density spine. -/
theorem mark_count (x n : ℕ) : marks (invWord x n) = Inverse.odds n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [invWord_marks, ih, Inverse.odds]

theorem weight_eq (x n : ℕ) : weight (invWord x n) = Inverse.factor n x := by
  rw [weight, mark_count, invWord_length, Inverse.factor]

theorem payment (x n : ℕ) : weight (invWord x n) * (x:ℝ) ≤ (orbit n x : ℝ) := by
  rw [weight_eq, Inverse.factor, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (orbit n x : ℝ)]
  exact_mod_cast Inverse.affine_le n x

end CollatzDeltaOne.PrimeTransfer.Frontier14.Prefix
end
