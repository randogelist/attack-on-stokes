import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskBoxPowers
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskBoxBracket
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskAlgebraic

/-!
# Integer enclosures for the finite Taylor coefficients

The first sum uses the fifteen Dirichlet terms at k = 1, …, 15.
The second is the binomial product rule at k = 16. The reciprocal
factorial scales their sum to a Taylor coefficient.
-/

noncomputable section
namespace BKQ

def boxCoeff (u v : DBox) (n : ℕ) : DBox :=
  let head := DBox.sum (fun k => boxRaw u (k + 1) n) 15
  let tail := DBox.sum (fun i =>
    ((DBox.rat (n.choose i : ℤ) 0 1).mul (boxRaw u 16 i)).mul
      (boxBracket u v (n - i))) (n + 1)
  (DBox.rat 1 0 (n.factorial : ℤ)).mul (head.add tail)

private theorem boxCoeff_range (f : ℕ → ℂ) :
    (∑ k ∈ Finset.Ico 1 16, f k) = ∑ k ∈ Finset.range 15, f (k + 1) := by
  rw [Finset.sum_Ico_eq_sum_range f 1 16, show (16 : ℕ) - 1 = 15 by rfl]
  exact Finset.sum_congr rfl fun k _ => congrArg f (Nat.add_comm 1 k)

private theorem boxCoeff_factorial (n : ℕ) :
    (DBox.rat 1 0 (n.factorial : ℤ)).Covers (n.factorial : ℂ)⁻¹ := by
  have hp : (0 : ℤ) < (n.factorial : ℤ) := by exact_mod_cast Nat.factorial_pos n
  simpa only [Int.cast_one, Int.cast_natCast, one_div] using
    DBox.real_covers 1 (n.factorial : ℤ) hp

theorem boxCoeff_covers (u v : DBox) (a : ℂ)
    (ha : u.Covers a) (hv : v.Covers ((a - 1)⁻¹)) (n : ℕ) :
    (boxCoeff u v n).Covers (emRationalCoeff a n) := by
  rw [emRationalCoeff, emLinCoeff, boxCoeff_range (fun k => emApproxRaw a k n)]
  unfold boxCoeff
  refine (boxCoeff_factorial n).mul (DBox.Covers.add ?_ ?_)
  · refine DBox.sum_covers _ _ _ ?_
    intro k hk
    exact boxRaw_covers u a ha (k + 1) n (by omega) (by omega)
  · refine DBox.sum_covers _ _ _ ?_
    intro i _
    have hc : (DBox.rat (n.choose i : ℤ) 0 1).Covers (n.choose i : ℂ) := by
      simpa only [Int.cast_natCast] using DBox.int_covers (n.choose i : ℤ)
    exact (hc.mul (boxRaw_covers u a ha 16 i (by norm_num) le_rfl)).mul
      (boxBracket_covers u v a ha hv (n - i))

end BKQ
end
