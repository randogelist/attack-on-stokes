import UniversalRows

/-! The integer Horner recursion reduces to a polynomial of the same degree
modulo every prime, including primes dividing all the listed coefficients. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction

private def hornerMod (p : ℕ) : List ℤ → Polynomial (ZMod p)
  | [] => 1
  | a :: xs => Polynomial.X * hornerMod p xs + Polynomial.C (a : ZMod p)

private theorem hornerMod_degree (p : ℕ) [Fact (Nat.Prime p)] (xs : List ℤ) :
    hornerMod p xs ≠ 0 ∧ (hornerMod p xs).natDegree = xs.length := by
  induction xs with
  | nil => simp [hornerMod]
  | cons a xs ih =>
    have hd : (hornerMod p (a :: xs)).natDegree = (a :: xs).length := by
      rw [hornerMod, Polynomial.natDegree_add_C, Polynomial.natDegree_X_mul ih.1,
        ih.2, List.length_cons]
    refine ⟨?_, hd⟩
    intro he
    rw [he, Polynomial.natDegree_zero, List.length_cons] at hd
    omega

private theorem hornerMod_eval (p x : ℕ) (xs : List ℤ) :
    (hornerMod p xs).eval (x : ZMod p) = (evalMonic xs x : ZMod p) := by
  induction xs with
  | nil => simp [hornerMod, evalMonic]
  | cons a xs ih =>
    have he : evalMonic (a :: xs) x = a + (x : ℤ) * evalMonic xs x := rfl
    rw [hornerMod, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, ih, he, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_comm]

/-- Distinct integer representatives in the defining range yield distinct
roots of a nonzero polynomial over the prime field. -/
theorem roots_le_length (xs : List ℤ) (p : ℕ) (hp : Nat.Prime p) :
    roots xs p ≤ xs.length := by
  classical
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨hne, hd⟩ := hornerMod_degree p xs
  calc
    roots xs p ≤ (hornerMod p xs).roots.toFinset.card := by
      unfold roots
      refine Finset.card_le_card_of_injOn (fun x : ℕ => (x : ZMod p)) ?_ ?_
      · intro x hx
        have he := (Finset.mem_filter.mp hx).2
        apply Multiset.mem_toFinset.mpr
        apply (Polynomial.mem_roots hne).mpr
        change (hornerMod p xs).eval (x : ZMod p) = 0
        rw [hornerMod_eval, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact Int.dvd_iff_emod_eq_zero.mpr he
      · intro x hx y hy hxy
        have h₁ : x < p := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
        have h₂ : y < p := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
        have hv : (x : ZMod p).val = (y : ZMod p).val := congrArg ZMod.val hxy
        rwa [ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₂] at hv
    _ ≤ (hornerMod p xs).roots.card := Multiset.toFinset_card_le _
    _ ≤ (hornerMod p xs).natDegree := Polynomial.card_roots' _
    _ = xs.length := hd

end CutConstruction
end
