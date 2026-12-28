import CollatzNaturalClock.Spine.Tail

namespace CollatzNaturalClock.BX106

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- At position i this is the coefficient of the current site in the
    final affine numerator, before adding the remaining offsets. -/
def coeff (z l i : ℕ) : ℕ :=
  2^i * 3^(oddCount z l - oddCount z i)

def energy (z l i : ℕ) : ℕ := coeff z l i * site z i

theorem energy_start (z l : ℕ) : energy z l 0 = 3^(oddCount z l) * z := by
  simp [energy, coeff, oddCount, site]

theorem energy_end (z l : ℕ) : energy z l l = 2^l * site z l := by
  simp [energy, coeff]

private theorem shortcut_eq (x : ℕ) :
    2 * shortcut x = 3^(x%2)*x + x%2 := by
  by_cases h : x%2 = 0
  · rw [shortcut, if_pos h, h, pow_zero, one_mul]
    omega
  · rw [shortcut, if_neg h, show x%2 = 1 by omega, pow_one]
    omega

theorem energy_step (z l i : ℕ) (hi : i+1 ≤ l) :
    energy z l (i+1) = energy z l i +
      2^i * 3^(oddCount z l - oddCount z (i+1)) * (site z i % 2) := by
  have ha : oddCount z l - oddCount z i =
      (oddCount z l - oddCount z (i+1)) + site z i % 2 := by
    have := odd_mono z hi
    rw [show oddCount z (i+1) = oddCount z i + site z i % 2 by rfl] at this ⊢
    omega
  unfold energy coeff
  rw [ha, pow_succ (2 : ℕ) i, pow_add (3 : ℕ),
    show site z (i+1) = shortcut (site z i) by rfl]
  calc
    _ = 2^i * 3^(oddCount z l - oddCount z (i+1)) *
        (2 * shortcut (site z i)) := by ring
    _ = _ := by rw [shortcut_eq]; ring

/-- Every odd input adds at least one unit of positive offset. -/
theorem energy_growth (z l i : ℕ) (hi : i ≤ l) :
    3^(oddCount z l) * z + oddCount z i ≤ energy z l i := by
  induction i with
  | zero => simp [energy_start, oddCount]
  | succ i ih =>
    have h := ih (by omega)
    rw [energy_step z l i hi]
    have hp : 1 ≤ 2^i * 3^(oddCount z l - oddCount z (i+1)) :=
      Nat.succ_le_of_lt (by positivity)
    have h' := Nat.mul_le_mul_right (site z i % 2) hp
    rw [one_mul] at h'
    change 3^(oddCount z l) * z + (oddCount z i + site z i % 2) ≤ _
    rw [← add_assoc]
    exact Nat.add_le_add h h'

def TailCap (z l C : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ l → 8^(l-i) * 3^(oddCount z l - oddCount z i) ≤ C * 15^(l-i)

theorem coeff_bound {z l C : ℕ} (ht : TailCap z l C) (i : ℕ) (hi : i ≤ l) :
    coeff z l i ≤ C * 2^l := by
  have hn := (ht i hi).trans (Nat.mul_le_mul_left C
    (Nat.pow_le_pow_left (by decide : (15:ℕ) ≤ 16) (l-i)))
  have he : (16:ℕ)^(l-i) = 8^(l-i)*2^(l-i) := mul_pow (8:ℕ) 2 _
  rw [he, mul_left_comm C] at hn
  have hx := Nat.le_of_mul_le_mul_left hn (by positivity)
  calc
    _ ≤ 2^i * (C * 2^(l-i)) := Nat.mul_le_mul_left _ hx
    _ = C * 2^l := by rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hi]

/-- After clearing 8^l the offset at step i is bounded by the difference
    between the consecutive reserves 8 C 16^i 15^(l-i). -/
private theorem energy_aux {z l C : ℕ} (ht : TailCap z l C) (i : ℕ) (hi : i ≤ l) :
    8^l * energy z l i ≤
      8^l * energy z l 0 + 8*C*16^i * 15^(l-i) := by
  induction i with
  | zero => exact Nat.le_add_right _ _
  | succ i ih =>
    let r := l-(i+1)
    have hr : l-i = r+1 := by unfold r; omega
    have he : (8:ℕ)^l * 2^i = 8 * 16^i * 8^r := by
      calc
        _ = (8^(i+1) * 8^r) * 2^i := by
          rw [← pow_add, show i+1+r = l by unfold r; omega]
        _ = _ := by rw [pow_succ (8 : ℕ) i, show (16:ℕ)^i = 8^i * 2^i from mul_pow (8 : ℕ) 2 _]; ring
    have hstep : 8^l * (2^i * 3^(oddCount z l - oddCount z (i+1)) * (site z i % 2)) ≤
        8*C*16^i * 15^r := by
      calc
        _ ≤ 8^l * (2^i * 3^(oddCount z l - oddCount z (i+1)) * 1) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = 8 * 16^i * (8^r * 3^(oddCount z l - oddCount z (i+1))) := by
          rw [mul_one, ← mul_assoc, he, mul_assoc]
        _ ≤ 8 * 16^i * (C * 15^r) := Nat.mul_le_mul_left _ (ht (i+1) hi)
        _ = _ := by ring
    have h := ih (by omega)
    rw [hr, pow_succ (15:ℕ) r] at h
    rw [energy_step z l i hi, mul_add, pow_succ (16:ℕ) i]
    change _ ≤ 8^l * energy z l 0 + 8*C*(16^i*16) * 15^r
    linarith only [h, hstep]

theorem offset_bound {z l C : ℕ} (ht : TailCap z l C) :
    2^l * site z l ≤ 3^(oddCount z l) * z + 8*C * 2^l := by
  have h := energy_aux ht l le_rfl
  rw [energy_end, energy_start, Nat.sub_self, pow_zero, mul_one,
    show (16:ℕ)^l = 8^l * 2^l from mul_pow (8 : ℕ) 2 _] at h
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (8:ℕ)^l by positivity)
  linarith only [h]

end CollatzNaturalClock.BX106
