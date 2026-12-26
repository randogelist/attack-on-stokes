import RHRedPrimeRoot.RRProfile.BX26.Spine.Envelope
import KTheta6N.Spine.PNTA_Consequences

set_option autoImplicit false

namespace RHRedPrimeRoot.RRProfile.BX26

open Filter

/-- Weak PNT gives the leading lower term of the integrated Mangoldt sum. -/
theorem eventual_lower (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (1/2 - ε) * (n : ℝ)^2 ≤ logV n := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (hcast.eventually (WeakPNT''.isLittleO.bound he))
  have hlin (k : ℕ) :
      (1 - ε) * (k : ℝ) ≤ Chebyshev.psi k + (M : ℝ) := by
    by_cases hk : M ≤ k
    · have h := hM k hk
      change ‖Chebyshev.psi (k : ℝ) - (k : ℝ)‖ ≤ ε * ‖(k : ℝ)‖ at h
      have hkNorm : ‖(k : ℝ)‖ = (k : ℝ) := by
        rw [Real.norm_eq_abs]
        exact abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)
      rw [hkNorm, Real.norm_eq_abs] at h
      linarith only [(abs_le.mp h).1, Nat.cast_nonneg (α := ℝ) M]
    · have hkm : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (by omega)
      linarith only [hkm, Chebyshev.psi_nonneg (k : ℝ),
        mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) k)]
  have hquad (n : ℕ) :
      (1 - ε) * (n : ℝ)^2 / 2 - ((M : ℝ) + 1) * (n : ℝ) ≤
        ∑ k ∈ Finset.range n, Chebyshev.psi k := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have hstep := hlin k
      ring_nf at ih hstep ⊢
      linarith only [ih, hstep, he]
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ((M : ℝ) + 1) / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hlarge : 2 * ((M : ℝ) + 1) ≤ (n : ℝ) * ε :=
    (div_le_iff₀ he).mp (hN.le.trans (Nat.cast_le.mpr hn))
  rw [logV_eq_psi]
  linarith only [hquad n, mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg (α := ℝ) n)]

end RHRedPrimeRoot.RRProfile.BX26
