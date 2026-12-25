import Spine.PAP687.SemiprimeCRTNative

/-!
PAP-687 prelean: native CRT realization of the off-diagonal
prime-pair Gram and its four-term occupancy expansion.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- The off-diagonal Gram for two normalized prime columns is
the semiprime Ramanujan sum at the native CRT center. -/
theorem native_primePairGram_offdiag
    {p q : ℕ} (C : NativeSemiprimeCRTData p q)
    (S : Finset ℤ) :
    (∑ n ∈ S,
      normalizedPrimeColumn p C.centerP n *
        normalizedPrimeColumn q C.centerQ n) =
      ((p : ℝ) * q)⁻¹ *
        ∑ n ∈ S,
          semiprimeCRTKernel C.toSemiprimeCRTData n := by
  exact primePairGram_offdiag_CRT C.toSemiprimeCRTData S

/-- The native off-diagonal Gram is the exact four-term
occupancy expression, including the joint pq class. -/
theorem native_primePairGram_offdiag_occupancy
    {p q : ℕ} (C : NativeSemiprimeCRTData p q)
    (S : Finset ℤ) :
    (∑ n ∈ S,
      normalizedPrimeColumn p C.centerP n *
        normalizedPrimeColumn q C.centerQ n) =
      ((p : ℝ) * q)⁻¹ *
        ((S.card : ℝ)
          - (p : ℝ) *
              (∑ n ∈ S, intDivIndicator p (n - C.centerP))
          - (q : ℝ) *
              (∑ n ∈ S, intDivIndicator q (n - C.centerQ))
          + (p : ℝ) * (q : ℝ) *
              (∑ n ∈ S,
                intDivIndicator (p * q)
                  (n - nativeCRTIntegerCenter C))) := by
  exact primePairGram_offdiag_occupancy C.toSemiprimeCRTData S

end Erdos687Jacobs.Spine.PAP687
