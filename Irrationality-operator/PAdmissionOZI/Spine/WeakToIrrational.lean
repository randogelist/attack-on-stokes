import PAdmissionOZI.Spine.Interfaces

namespace PAdmissionOZI

theorem weakKings_implies_polynomialIrrationality
    (S : ObservableSystem)
    (hB : WeakKingsCofinal S)
    (hPNT : PNTAbelianProvider S) :
    PolynomialObservableIrrationality S := by
  intro f hf hrat
  rcases hrat with ⟨a, q, hq, hvalue⟩
  obtain ⟨J, hJ2, hfactorial⟩ :=
    natFactorialCofinality.eventually_dvd_factorial q hq
  obtain ⟨j, hj, hzero⟩ := hB f hf J hJ2
  have hdiv : q ∣ Nat.factorial j := hfactorial j hj
  have hL : 0 < Nat.factorial j := Nat.factorial_pos j
  have hphase :
      ∀ σ : ℝ,
        S.twistedLogDerivative f j σ =
          S.untwistedLogDerivative j σ :=
    S.rationalPhaseCollapse f j a q hq hdiv hL hvalue
  let U : ℝ → ℂ := fun σ =>
    ((σ - 1 : ℝ) : ℂ) * S.untwistedLogDerivative j σ
  let T : ℝ → ℂ := fun σ =>
    ((σ - 1 : ℝ) : ℂ) * S.twistedLogDerivative f j σ
  have heq : U =ᶠ[nhdsWithin 1 (Set.Ioi 1)] T :=
    Filter.Eventually.of_forall fun σ => by
      simp [U, T, hphase σ]
  have hj2 : 2 ≤ j := le_trans hJ2 hj
  have hone0 := hPNT.untwistedAbelianLimit j hj2
  have hone : Filter.Tendsto T (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (1 : ℂ)) :=
    hone0.congr' heq
  have hEq : (0 : ℂ) = 1 :=
    tendsto_nhds_unique hzero hone
  exact zero_ne_one hEq

end PAdmissionOZI
