import ClassEuler
import PolarData
import PolarGrowth
import PrimitiveLaplace

set_option maxHeartbeats 6000000

noncomputable section

namespace PNTPolar

open GRHReorg.SignedLandau

/-- Unconditional continuation and residue inputs leave only the identification
of the transform in its right half-plane of absolute convergence. -/
theorem polarIdentity_of_rightMellin (M : ℕ) [NeZero M] {σ : ℝ} (hσ : 0 ≤ σ)
    (h : RightMellin M σ) : PolarIdentity M σ := by
  obtain ⟨C, hC⟩ := signed_growth M hσ
  exact ⟨signed_measurable M σ, C, polarCandidate M σ, candidate_meromorphic M σ,
    hC, h, candidate_analytic_right M hσ, candidate_residue M hσ⟩


/-- Match the right-half-plane Fubini identity with the class-one Euler sum. -/
theorem rightMellin (M : ℕ) [NeZero M] {σ : ℝ} (hσ : 0 < σ) : RightMellin M σ := by
  intro z hz
  have hs : 1 < (z + (σ : ℂ)).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    linarith
  rw [NativePrimitiveLaplace.primitive_transform M hσ z hz,
    NativeClassEuler.deficitMellin M _ hs]
  simp only [polarCandidate, div_div, mul_assoc]

/-- Concrete signed Landau polar identity, including the multiplicities at
zeros, for every positive modulus and positive real exponent. -/
theorem polarIdentity (M : ℕ) [NeZero M] {σ : ℝ} (hσ : 0 < σ) : PolarIdentity M σ :=
  polarIdentity_of_rightMellin M hσ.le (rightMellin M hσ)

/-- Instantiates the analytic premise of the v2 all-character HVR route. -/
theorem polarAtFactorials : NativePrimeBridge.PolarAtFactorials := by
  intro j _
  letI : NeZero j.factorial := ⟨Nat.factorial_ne_zero j⟩
  apply polarIdentity j.factorial
  unfold NativePrimeBridge.sigma
  positivity

theorem textbookGRH_of_normalizedRate (h : NativePrimeBridge.CofinalNormalizedRate) :
    CayleyGRHStrong.TextbookGeneralizedRiemannHypothesis :=
  NativePrimeBridge.hvr_GRH_of_normalizedRate polarAtFactorials h

theorem textbookGRH_of_finitePrimeBound (h : NativePrimeBridge.CofinalFiniteLower) :
    CayleyGRHStrong.TextbookGeneralizedRiemannHypothesis :=
  NativePrimeBridge.hvr_GRH_of_finiteLower polarAtFactorials h

end PNTPolar
end

#print axioms PNTPolar.rightMellin
#print axioms PNTPolar.polarIdentity
#print axioms PNTPolar.polarAtFactorials
#print axioms PNTPolar.textbookGRH_of_normalizedRate
#print axioms PNTPolar.textbookGRH_of_finitePrimeBound
