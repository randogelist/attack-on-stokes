import KTheta6N.Spine.Apery_Arith_TauBound

/-!
Candidate shifted-Newton bridge. Consecutive values of a rational polynomial
at any integer translate of 0,...,d control all integer values at the same
p-adic depth. No Lean compiler has run on this source.
-/

open Polynomial Finset
open scoped BigOperators

namespace KTheta.SmallFocus.Newton

noncomputable section

/-- Binomial-basis polynomials take p-integral values at all integers. -/
theorem bin_eval_int (p k : ℕ) [Fact p.Prime] (z : ℤ) :
    Apery.VG p ((Apery.bin k).eval (z : ℚ)) 0 := by
  induction k generalizing z with
  | zero => simpa [Apery.bin_zero] using (Apery.VG.one (p := p))
  | succ k ih =>
    have hnegative : ∀ t : ℕ,
        Apery.VG p ((Apery.bin (k+1)).eval (-(t : ℚ))) 0 := by
      intro t
      induction t with
      | zero =>
          simp only [Nat.cast_zero, neg_zero]
          rw [Apery.bin_eval_zero (by omega : 1 ≤ k+1)]
          exact Apery.VG.zero 0
      | succ t iht =>
          have h := congrArg (fun Q : ℚ[X] => Q.eval (-((t+1 : ℕ) : ℚ)))
            (Apery.bin_comp_add_one k)
          simp only [Polynomial.eval_comp, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_one] at h
          have hx : -((t+1 : ℕ) : ℚ) + 1 = -(t : ℚ) := by push_cast; ring
          rw [hx] at h
          have hi := ih (-((t+1 : ℕ) : ℤ))
          have hc : ((-((t+1 : ℕ) : ℤ) : ℤ) : ℚ) = -((t+1 : ℕ) : ℚ) := by
            push_cast; rfl
          rw [hc] at hi
          have hsub := iht.sub hi
          have heq : (Apery.bin (k+1)).eval (-((t+1 : ℕ) : ℚ)) =
              (Apery.bin (k+1)).eval (-(t : ℚ)) -
                (Apery.bin k).eval (-((t+1 : ℕ) : ℚ)) := by linarith
          rw [heq]
          exact hsub
    cases z with
    | ofNat t =>
        simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, Apery.bin_eval_nat] using
          (Apery.VG.natCast (p := p) (t.choose (k+1)))
    | negSucc t =>
        have h := hnegative (t+1)
        simpa only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one] using h

/-- A p-adically bounded binomial representation has the same depth at
every integer, including negative integers. -/
theorem binRep_eval_int (p d : ℕ) [Fact p.Prime] (β : ℚ) (P : ℚ[X])
    (h : Apery.BinRep p d β P) (z : ℤ) : Apery.VG p (P.eval (z : ℚ)) β := by
  obtain ⟨e, hP, he⟩ := h
  rw [hP, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  apply Apery.VG.sum
  intro k hk
  have hkd : k ≤ d := by have := Finset.mem_range.mp hk; omega
  have hm := (he k hkd).mul (bin_eval_int p k z)
  simpa only [add_zero] using hm

/-- Values on any d+1 consecutive integer nodes give the same valuation
bound at all integer arguments. -/
theorem values_of_shifted_values (p d : ℕ) [Fact p.Prime] (β : ℚ)
    (P : ℚ[X]) (a : ℤ) (hdeg : P.natDegree ≤ d)
    (hv : ∀ m ≤ d, Apery.VG p (P.eval ((a : ℚ) + m)) β) :
    ∀ z : ℤ, Apery.VG p (P.eval (z : ℚ)) β := by
  let Q : ℚ[X] := P.comp (X + C (a : ℚ))
  have hQdeg : Q.natDegree ≤ d := by
    unfold Q
    have h : (P.comp (X + C (a : ℚ))).natDegree ≤
        P.natDegree * (X + C (a : ℚ)).natDegree := Polynomial.natDegree_comp_le
    simp only [Polynomial.natDegree_X_add_C, mul_one] at h
    exact h.trans hdeg
  have hQvalues : ∀ m ≤ d, Apery.VG p (Q.eval (m : ℚ)) β := by
    intro m hm
    have h := hv m hm
    simpa [Q, Polynomial.eval_comp, add_comm] using h
  have hrep := Apery.binRep_of_values (p := p) hQdeg hQvalues
  intro z
  have h := binRep_eval_int p d β Q hrep (z-a)
  simpa [Q, Polynomial.eval_comp] using h

end
end KTheta.SmallFocus.Newton
