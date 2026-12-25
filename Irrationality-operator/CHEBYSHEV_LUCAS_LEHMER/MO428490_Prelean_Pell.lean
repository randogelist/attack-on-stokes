import Mathlib.NumberTheory.PellMatiyasevic

/-!
MO-428490 Pell/Lucas pre-Lean bridge.
Static candidate only; not compiled by Leaner-04.
It identifies the c=4 Lucas-U recurrence with the native Pell y-sequence
at Pell parameter a=2 and extracts the divisibility half of gcd structure.
-/

namespace OMA.MO428490_Prelean_Pell

private theorem pellParam : 1 < 2 := by decide

/-- The natural Lucas-U sequence for trace parameter c=4. -/
def lucasU4 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 4 * lucasU4 (n + 1) - lucasU4 n

@[simp] theorem lucasU4_zero : lucasU4 0 = 0 := rfl
@[simp] theorem lucasU4_one : lucasU4 1 = 1 := rfl

theorem lucasU4_step (n : ℕ) :
    lucasU4 (n + 2) = 4 * lucasU4 (n + 1) - lucasU4 n := rfl

/-- The native Pell y-coordinate has the same c=4 recurrence. -/
theorem pell_yn_four_step (n : ℕ) :
    Pell.yn pellParam (n + 2) =
      4 * Pell.yn pellParam (n + 1) - Pell.yn pellParam n := by
  have h := Pell.yn_succ_succ pellParam n
  omega

/-- Exact identification of Uₙ(4) with the native Pell y-coordinate. -/
theorem lucasU4_eq_pell_yn (n : ℕ) :
    lucasU4 n = Pell.yn pellParam n := by
  induction n using Nat.twoStepInduction with
  | zero =>
      simp [lucasU4, Pell.yn_zero]
  | one =>
      simp [lucasU4, Pell.yn_one]
  | more n h₁ h₂ =>
      rw [lucasU4_step, h₁, h₂, pell_yn_four_step]

/-- Pell y-index divisibility along multiples. -/
theorem pell_yn_dvd_multiple (m k : ℕ) :
    Pell.yn pellParam m ∣ Pell.yn pellParam (m * k) :=
  Pell.y_mul_dvd pellParam m k

/-- The Pell x-coordinate at a multiple index is coprime to the
Pell y-coordinate at the original index. -/
theorem pell_yn_coprime_xn_multiple (m k : ℕ) :
    Nat.Coprime (Pell.yn pellParam m) (Pell.xn pellParam (m*k)) :=
  Nat.Coprime.symm <|
    (Pell.xy_coprime pellParam (m*k)).coprime_dvd_right
      (pell_yn_dvd_multiple m k)

/-- Euclidean quotient/remainder decomposition of the Pell y-sequence. -/
theorem pell_yn_euclidean_decomposition (m n : ℕ) :
    Pell.yn pellParam n =
      Pell.xn pellParam (m*(n/m)) * Pell.yn pellParam (n%m) +
        Pell.yn pellParam (m*(n/m)) * Pell.xn pellParam (n%m) := by
  rw [← Nat.mod_add_div n m, Pell.yn_add]
  ring

/-- The Pell sequence at gcd-index divides both corresponding terms. -/
theorem pell_yn_gcd_dvd (m n : ℕ) :
    Pell.yn pellParam (Nat.gcd m n) ∣
      Nat.gcd (Pell.yn pellParam m) (Pell.yn pellParam n) := by
  apply Nat.dvd_gcd
  · exact (Pell.y_dvd_iff pellParam (Nat.gcd m n) m).2
      (Nat.gcd_dvd_left m n)
  · exact (Pell.y_dvd_iff pellParam (Nat.gcd m n) n).2
      (Nat.gcd_dvd_right m n)

/-- The corresponding divisibility statement for the c=4 Lucas-U sequence. -/
theorem lucasU4_gcd_dvd (m n : ℕ) :
    lucasU4 (Nat.gcd m n) ∣ Nat.gcd (lucasU4 m) (lucasU4 n) := by
  rw [lucasU4_eq_pell_yn, lucasU4_eq_pell_yn, lucasU4_eq_pell_yn]
  exact pell_yn_gcd_dvd m n


/-- Adding a multiple of the first gcd argument does not change the gcd. -/
theorem gcd_add_of_dvd_right (a b c : ℕ) (hc : a ∣ c) :
    Nat.gcd a (b + c) = Nat.gcd a b := by
  apply Nat.dvd_antisymm
  · apply Nat.gcd_greatest
    · exact Nat.gcd_dvd_left a (b+c)
    · exact (Nat.dvd_add_iff_left
        (Nat.dvd_trans (Nat.gcd_dvd_left a (b+c)) hc)).mp
          (Nat.gcd_dvd_right a (b+c))
    · intro d hda hdb
      apply Nat.dvd_gcd hda
      exact (Nat.dvd_add_iff_left (Nat.dvd_trans hda hc)).mpr hdb
  · apply Nat.dvd_gcd
    · exact Nat.gcd_dvd_left a b
    · exact Nat.dvd_add (Nat.gcd_dvd_right a b) (Nat.dvd_trans (Nat.gcd_dvd_left a b) hc)

/-- A coprime multiplicative factor can be cancelled inside a gcd. -/
theorem gcd_mul_left_cancel_of_coprime (a x y : ℕ)
    (hcop : Nat.Coprime a x) :
    Nat.gcd a (x*y) = Nat.gcd a y := by
  apply Nat.dvd_antisymm
  · apply Nat.gcd_greatest
    · exact Nat.gcd_dvd_left a (x*y)
    · have hdx : Nat.Coprime (Nat.gcd a (x*y)) x :=
        hcop.coprime_dvd_left (Nat.gcd_dvd_left a (x*y))
      exact (hdx.dvd_mul_right).mp
        (by simpa [mul_comm] using Nat.gcd_dvd_right a (x*y))
    · intro d hda hprod
      have hdx : Nat.Coprime d x := hcop.coprime_dvd_left hda
      exact (hdx.dvd_mul_right).mp (by simpa [mul_comm] using hprod)
  · apply Nat.dvd_gcd
    · exact Nat.gcd_dvd_left a y
    · exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right a y) x

/-- Exact Euclidean gcd reduction for the Pell y-coordinate. -/
theorem pell_yn_gcd_euclidean (m n : ℕ) (hm : 0 < m) :
    Nat.gcd (Pell.yn pellParam m) (Pell.yn pellParam n) =
      Nat.gcd (Pell.yn pellParam m) (Pell.yn pellParam (n % m)) := by
  let q := n / m
  let r := n % m
  have hdiv : Pell.yn pellParam m ∣ Pell.yn pellParam (m*q) :=
    pell_yn_dvd_multiple m q
  have hcop : Nat.Coprime (Pell.yn pellParam m) (Pell.xn pellParam (m*q)) :=
    pell_yn_coprime_xn_multiple m q
  have hdecomp :
      Pell.yn pellParam n =
        Pell.xn pellParam (m*q) * Pell.yn pellParam r +
          Pell.yn pellParam (m*q) * Pell.xn pellParam r := by
    simpa [q, r] using pell_yn_euclidean_decomposition m n
  calc
    Nat.gcd (Pell.yn pellParam m) (Pell.yn pellParam n)
        = Nat.gcd (Pell.yn pellParam m)
            (Pell.xn pellParam (m*q) * Pell.yn pellParam r +
              Pell.yn pellParam (m*q) * Pell.xn pellParam r) := by rw [hdecomp]
    _ = Nat.gcd (Pell.yn pellParam m)
          (Pell.xn pellParam (m*q) * Pell.yn pellParam r) := by
            apply gcd_add_of_dvd_right
            exact dvd_mul_of_dvd_left hdiv _
    _ = Nat.gcd (Pell.yn pellParam m) (Pell.yn pellParam r) :=
          gcd_mul_left_cancel_of_coprime _ _ _ hcop

/-- Full strong divisibility of the Pell y-coordinate, by Euclidean
induction on the two indices. -/
theorem pell_yn_strong_divisibility (m n : ℕ) :
    Nat.gcd (Pell.yn pellParam m) (Pell.yn pellParam n) =
      Pell.yn pellParam (Nat.gcd m n) := by
  refine Nat.gcd.induction m n ?_ ?_
  · intro n
    simp [Pell.yn_zero]
  · intro m n hm ih
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    rw [pell_yn_gcd_euclidean m n hmpos, Nat.gcd_comm,
      ih, ← Nat.gcd_rec]

/-- Full strong divisibility for the c=4 Lucas-U sequence. -/
theorem lucasU4_strong_divisibility (m n : ℕ) :
    Nat.gcd (lucasU4 m) (lucasU4 n) = lucasU4 (Nat.gcd m n) := by
  rw [lucasU4_eq_pell_yn, lucasU4_eq_pell_yn, lucasU4_eq_pell_yn]
  exact pell_yn_strong_divisibility m n

end OMA.MO428490_Prelean_Pell
