import ODD_ZETA_SERIOUS_CANDIDATE_KGRH.Spine.LogDerivative

set_option autoImplicit false
noncomputable section

namespace AttackOnZetaSeriousCandidateKGRH

/--
The canonical full KGRH-STRONG endpoint.

For every odd-zeta weight k >= 1 and every progression modulus L >= 2,
the actual KINGS prime Euler function has a holomorphic, zero-free
continuation to the half-plane Re(s) > 1/2, agreeing with its original
Euler-series definition on Re(s) > 1.

No RH, AHVR, AHVRPNT, HVR, FDSP, KING, or other conjectural input is
included in this definition.
-/
def KGRHStrongAll : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ L : ℕ, 2 ≤ L →
      Nonempty (StrongKGRHSlice k L)

/--
The first reduced receiving endpoint: the actual logarithmic derivative
has a holomorphic continuation to Re(s) > 1/2 and agrees with the
original arithmetic prime Dirichlet series on Re(s) > 1.
-/
structure StrongKGRHActualLogDerivativeSlice (k L : ℕ) where
  modulus_ge_two : 2 ≤ L
  D : ℂ → ℂ
  analytic : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → AnalyticAt ℂ D s
  arithmeticAgreement : ∀ s : ℂ, 1 < s.re →
    D s = (L.totient : ℂ) * kingsPrimeSeries k L s

/-- The arithmetic logarithmic derivative attached to a strong slice. -/
def StrongKGRHSlice.actualLogDerivative {k L : ℕ}
    (H : StrongKGRHSlice k L) : ℂ → ℂ :=
  logDerivative H

/--
A strong KGRH slice yields its actual logarithmic-derivative continuation.
This is the first reduction of the full endpoint; it does not assert the
converse reconstruction from an arbitrary holomorphic D.
-/
theorem StrongKGRHSlice.toActualLogDerivative
    {k L : ℕ} (H : StrongKGRHSlice k L) :
    Nonempty (StrongKGRHActualLogDerivativeSlice k L) := by
  refine ⟨{
    modulus_ge_two := H.modulus_ge_two
    D := logDerivative H
    analytic := ?_
    arithmeticAgreement := ?_
  }⟩
  · intro s hs
    have hK : AnalyticAt ℂ H.K s := H.analytic s hs
    have hK0 : H.K s ≠ 0 := H.zeroFree s hs
    simpa [logDerivative, neg_div] using (hK.deriv.div hK hK0).neg
  · intro s hs
    exact strongKGRH_logDerivativeAgreement (H := H) hs

/-- The full all-weight/all-modulus actual-RR receiving endpoint. -/
def KGRHActualLogDerivativeAll : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ L : ℕ, 2 ≤ L →
      Nonempty (StrongKGRHActualLogDerivativeSlice k L)

/--
First reduction: full KGRH-STRONG supplies the actual arithmetic
logarithmic-derivative continuation at every weight and modulus.
-/
theorem KGRHStrongAll.toActualLogDerivativeAll
    (h : KGRHStrongAll) :
    KGRHActualLogDerivativeAll := by
  intro k hk L hL
  obtain ⟨H⟩ := h k hk L hL
  exact StrongKGRHSlice.toActualLogDerivative H

end AttackOnZetaSeriousCandidateKGRH
