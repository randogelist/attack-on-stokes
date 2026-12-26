import RHRedPrimeRoot.RRProfile.BX26.Spine.Envelope
import RHRed.PrimeShortcut

/-! The LCM product and the level-one Riesz sum have the same first difference. -/

set_option autoImplicit false

namespace RHRedPrimeRoot.RRProfile.BX26

theorem logV_eq_primeSum (n : ℕ) : logV n = RHRed.primeSum n := by
  rw [logV_eq_psi]
  induction n with
  | zero => simp [RHRed.primeSum]
  | succ n ih =>
    have hI : Finset.Icc 0 (n + 1) = insert (n + 1) (Finset.Icc 0 n) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hne : n + 1 ∉ Finset.Icc 0 n := by simp
    rw [Finset.sum_range_succ, ih, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    unfold RHRed.primeSum
    rw [hI, Finset.sum_insert hne, sub_self, zero_mul, zero_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_succ]
    ring

end RHRedPrimeRoot.RRProfile.BX26
