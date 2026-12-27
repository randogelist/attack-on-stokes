import EmporerAllDimensions.DimensionFractal.Spine.Joint

/-! # Reading a row address from two supports -/

set_option autoImplicit false

namespace EmporerAllDimensions.DimensionFractal

def digitAt (m : ℕ) : ℕ → Fin 3
  | 0 => low m
  | k+1 => digitAt (m/3) k

theorem Digital.probe {F : Array3} (h : Digital F) (h0 : ∀ a, F a 0 = 1)
    (m k : ℕ) : F m (3^k) = F (digitAt m k).val 1 := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero, h.peel m 1]
    change F (m/3) 0 * F (low m).val 1 = F (low m).val 1
    rw [h0, one_mul]
  | succ k ih =>
    have e := h (m/3) (3^k) (low m) 0
    rw [joinLow] at e
    change F m (3 * 3^k + 0) = F (m/3) (3^k) * F (low m).val 0 at e
    rw [Nat.add_zero, h0, mul_one, ih] at e
    rw [pow_succ', digitAt]
    exact e

theorem J_zero_right (m : ℕ) : J m 0 = 1 := by simp [J, P]

def probePair (m k : ℕ) : ℕ × ℕ := (hit (D m (3^k)), hit (J m (3^k)))

def decode (p : ℕ × ℕ) : Fin 3 :=
  if p.1 = 0 then 1 else if p.2 = 0 then 0 else 2

private theorem decode_digit (i : Fin 3) :
    decode (hit (D i.val 1), hit (J i.val 1)) = i := by
  fin_cases i <;> decide

theorem read_digit (m k : ℕ) : decode (probePair m k) = digitAt m k := by
  have hd : Digital D := D_ternary
  have hj : Digital J := J_ternary
  unfold probePair
  rw [hd.probe D_zero_right m k, hj.probe J_zero_right m k, decode_digit]

theorem digits_determine (r a b : ℕ) (ha : a < 3^r) (hb : b < 3^r)
    (h : ∀ k < r, digitAt a k = digitAt b k) : a = b := by
  induction r generalizing a b with
  | zero =>
    rw [pow_zero] at ha hb
    omega
  | succ r ih =>
    rw [pow_succ] at ha hb
    have hu : a % 3 = b % 3 := congrArg Fin.val (h 0 (Nat.succ_pos r))
    have ht : a / 3 = b / 3 :=
      ih (a/3) (b/3) (by omega) (by omega)
        (fun k hk => h (k+1) (Nat.succ_lt_succ hk))
    omega

theorem probes_determine (r a b : ℕ) (ha : a < 3^r) (hb : b < 3^r)
    (h : ∀ k < r, probePair a k = probePair b k) : a = b := by
  apply digits_determine r a b ha hb
  intro k hk
  rw [← read_digit, ← read_digit b k, h k hk]

end EmporerAllDimensions.DimensionFractal
