import ODD_ZETA_SERIOUS_CANDIDATE_KGRH.Spine.StrongAll

set_option autoImplicit false
noncomputable section

namespace AttackOnZetaSeriousCandidateKGRH

/--
The actual arithmetic RR primitive package.

F is a holomorphic continuation of the KGRH exponent. D is its
logarithmic-derivative readout, with the exact arithmetic prime-series
agreement on Re(s)>1. The derivative identity fixes the sign convention:
F' = -D.
-/
structure StrongKGRHActualRRPrimitiveSlice (k L : ℕ) where
  modulus_ge_two : 2 ≤ L
  F : ℂ → ℂ
  D : ℂ → ℂ
  F_analytic : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → AnalyticAt ℂ F s
  D_analytic : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → AnalyticAt ℂ D s
  primitive_identity : ∀ s : ℂ, (1 / 2 : ℝ) < s.re →
    deriv F s = -D s
  arithmeticAgreement : ∀ s : ℂ, 1 < s.re →
    D s = (L.totient : ℂ) * kingsPrimeSeries k L s
  exponentAgreement : ∀ s : ℂ, 1 < s.re →
    F s = (L.totient : ℂ) *
      LSeries (kingsEulerCoeff k L) s

/-- The actual-RR primitive gives the holomorphic zero-free KGRH slice. -/
theorem StrongKGRHActualRRPrimitiveSlice.toStrongKGRHSlice
    {k L : ℕ} (H : StrongKGRHActualRRPrimitiveSlice k L) :
    Nonempty (StrongKGRHSlice k L) := by
  refine ⟨{
    modulus_ge_two := H.modulus_ge_two
    K := fun s => Complex.exp (H.F s)
    analytic := ?_
    zeroFree := ?_
    eulerProduct := ?_
  }⟩
  · intro s hs
    exact (H.F_analytic s hs).cexp
  · intro s hs
    exact Complex.exp_ne_zero _
  · intro s hs
    exact congrArg Complex.exp (H.exponentAgreement s hs)

/-- All-weight/all-modulus actual-RR primitive endpoint. -/
def KGRHActualRRPrimitiveAll : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ L : ℕ, 2 ≤ L →
      Nonempty (StrongKGRHActualRRPrimitiveSlice k L)

/-- The primitive receiver implies full KGRH-STRONG. -/
theorem KGRHActualRRPrimitiveAll.toKGRHStrongAll
    (h : KGRHActualRRPrimitiveAll) :
    KGRHStrongAll := by
  intro k hk L hL
  obtain ⟨H⟩ := h k hk L hL
  exact H.toStrongKGRHSlice

end AttackOnZetaSeriousCandidateKGRH
