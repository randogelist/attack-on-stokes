import PAdmissionOZIConditional.Spine.AnalyticBridges

namespace PAdmissionOZIConditional

/-- B → A₀ is a theorem once the fixed-modulus untwisted PNT-AP
residue-one provider is supplied. The proof uses factorial cofinality
and the exact rational phase collapse. -/
theorem polynomialObservableIrrationality_of_weakAdmission
    (hB : WeakPolynomialKingsAdmission)
    (hPNT : UntwistedKINGS_PNT_AP) :
    PolynomialObservableIrrationality := by
  intro P hP hrat
  obtain ⟨a, q, hq, hvalue⟩ := hrat
  obtain ⟨j, hJ, hzero⟩ :=
    hB P hP (max 2 q) (by omega)
  have h2j : 2 ≤ j := by omega
  have hqj : q ≤ j := by omega
  have hqdiv : q ∣ Nat.factorial j :=
    Nat.dvd_factorial hq hqj
  have hphase :
      ∀ σ : ℝ,
        oddZetaKingsLogDerivative P j σ =
          oddZetaKingsUntwistedLogDerivative j σ := by
    intro σ
    exact oddZetaKings_rationalPhaseCollapse
      P j a q hq hqdiv hvalue σ
  have hzeroLimit : WeakAbelianLimit (oddZetaKingsLogDerivative P j) :=
    hzero
  have honeLimit :
      Filter.Tendsto
        (fun σ : ℝ =>
          ((σ - 1 : ℝ) : ℂ) *
            oddZetaKingsUntwistedLogDerivative j σ)
        (nhdsWithin 1 (Set.Ioi 1))
        (𝓝 (1 : ℂ)) :=
    hPNT j h2j
  have heq :
      (fun σ : ℝ =>
        ((σ - 1 : ℝ) : ℂ) *
          oddZetaKingsUntwistedLogDerivative j σ) =ᶠ[
          nhdsWithin 1 (Set.Ioi 1)]
      (fun σ : ℝ =>
        ((σ - 1 : ℝ) : ℂ) *
          oddZetaKingsLogDerivative P j σ) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [hphase σ]
  have honeTwisted :=
    honeLimit.congr' heq
  have h01 : (0 : ℂ) = 1 :=
    tendsto_nhds_unique hzeroLimit honeTwisted
  exact (by norm_num : (0 : ℂ) ≠ 1) h01

end PAdmissionOZIConditional
