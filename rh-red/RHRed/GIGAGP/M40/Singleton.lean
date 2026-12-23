import RHRed.GIGAGP.M40.Exponent
import RHRed.GIGAGP.M40.Divide

/-! The powered singleton input. No external search routine is part of the table. -/
set_option autoImplicit false
namespace GPArithmetic.M40
open Cell

/-- b unary marks, the separator, two prime marks, the colon, exponent
marks, and the final separator. The first input bit is scanned in state 0. -/
def singleInput (b e : ℕ) : Config :=
  R 0 [] (List.replicate b live ++ [bar, live, live, colon] ++ List.replicate e live ++ [bar])

theorem den_initial (n : ℕ) : den 0 n = List.replicate n live := by
  induction n with
  | zero => rfl
  | succ n ih => rw [den, ih]; rfl

theorem single_initial (b e : ℕ) :
    singleInput b e = R 0 [] (den 0 b ++ row live 0 e) := by
  simp only [den_initial, singleInput, row, List.append_assoc, List.replicate_zero,
    List.nil_append]

theorem paired (k n c e : ℕ) :
    Moves (R 1 [] (den k (2 * (n+1)) ++ row live c e))
      (R 0 [] (den (k+k+1) (n+1) ++ row live c e)) := by
  simpa only [row, List.append_assoc] using
    divide_pair k n (List.replicate c colon ++ List.replicate e live ++ [bar])

theorem isolated (k c e : ℕ) :
    Moves (R 1 [] (den k 1 ++ row live c e))
      (R 0 [] (den k 1 ++ row counted c e)) := by
  simpa only [row, List.append_assoc] using
    divide_one k (List.replicate c colon ++ List.replicate e live ++ [bar])

/-- After a successful division the gap doubles and grows by one.
Once a single mark survives, all remaining attempts restore it. -/
theorem accept_stage (a e k c : ℕ) (x : Cell) (hx : x = live ∨ x = counted) (h : a ≤ e) :
    Accepts (R 0 [] (den k (2^a) ++ row x c e)) := by
  induction e generalizing a k c x with
  | zero =>
    rw [show a = 0 by omega, Nat.pow_zero]
    exact finish k c x hx
  | succ e ih =>
    apply (consume k _ c e x hx).accepts
    cases a with
    | zero =>
      rw [Nat.pow_zero]
      exact (isolated k (c+1) e).accepts (ih 0 k (c+1) counted (Or.inr rfl) (by omega))
    | succ a =>
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show (2 : ℕ)^a ≠ 0 from
        Nat.ne_of_gt (Nat.pow_pos (by decide)))
      have hi := ih a (k+k+1) (c+1) live (Or.inl rfl) (by omega)
      rw [Nat.pow_succ, Nat.mul_comm (2^a) 2, hn]
      rw [hn] at hi
      exact (paired k n (c+1) e).accepts hi

/-- Physical acceptance on all single-row inputs needed for the forward reduction. -/
theorem accepts_of_le {a e : ℕ} (h : a ≤ e) : Accepts (singleInput (2^a) e) := by
  rw [single_initial]
  exact accept_stage a e 0 0 live (Or.inl rfl) h

#print axioms accepts_of_le
end GPArithmetic.M40
