import RHRed.AHVRSeven.Spine.A01

/-!
TOP10_ARITHMETIC, A01–A07. The main entry is independent of AHVRQuick.
The optional Attach module connects this family to the last three statements.
-/

set_option autoImplicit false

namespace RHRed.AHVRSeven

/-- Each finite sum is least among all nonnegative prices satisfying
the same tests for this particular family and lift index. -/
theorem optimal_fit {P : Parameters} (D : Data P) :
    ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsFitFamily θ ∧
      ∀ j : D.LiftIndex,
        (∀ l : ℕ, IsLeast (allowed D θ j l) (intrinsicCost D θ j l)) ∧
        (∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → T.sum (intrinsicCost D θ j) ≤ D.B₀) ∧
        ∀ (T : Finset ℕ) (γ : ℕ → ℝ), (∀ l ∈ T, γ l ∈ allowed D θ j l) →
          T.sum (intrinsicCost D θ j) ≤ T.sum γ := by
  obtain ⟨θ, hθ⟩ := A01 D
  have hi := (fit_iff_intrinsic D θ).mp hθ
  refine ⟨θ, hθ, fun j ↦ ?_⟩
  obtain ⟨hn, hb⟩ := hi.denominators j
  have least (l : ℕ) := intrinsic_minimum D θ j l (hn l)
  exact ⟨least, hb, fun T γ hγ ↦ Finset.sum_le_sum fun l hl ↦ (least l).2 (hγ l hl)⟩

#print axioms RHRed.AHVRSeven.A01
#print axioms RHRed.AHVRSeven.A02
#print axioms RHRed.AHVRSeven.A03
#print axioms RHRed.AHVRSeven.A04
#print axioms RHRed.AHVRSeven.A05
#print axioms RHRed.AHVRSeven.A06
#print axioms RHRed.AHVRSeven.A07
#print axioms RHRed.AHVRSeven.optimal_fit
#print axioms RHRed.AHVRSeven.fit_iff_intrinsic
#print axioms RHRed.AHVRSeven.radius_iff
#print axioms RHRed.AHVRSeven.coefficientCut_iff
#print axioms RHRed.AHVRSeven.coefficientCut_iff_not_subset
#print axioms RHRed.AHVRSeven.blockMax_iff
#print axioms RHRed.AHVRSeven.pairingCut_iff
#print axioms RHRed.AHVRSeven.A06_uniform
#print axioms RHRed.AHVRSeven.A07_quotient

end RHRed.AHVRSeven
