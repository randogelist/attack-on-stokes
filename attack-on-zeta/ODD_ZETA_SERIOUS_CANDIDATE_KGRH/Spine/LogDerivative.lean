import ODD_ZETA_SERIOUS_CANDIDATE_KGRH.Spine.Inputs

set_option autoImplicit false
noncomputable section

namespace AttackOnZetaSeriousCandidateKGRH

/--
The strong KGRH continuation has the expected logarithmic derivative on
Re(s)>1. This is obtained directly from Mathlib's LSeries derivative
theorem and the Euler-product identity in StrongKGRHSlice.
-/
theorem strongKGRH_logDerivativeAgreement
    {k L : ℕ} (H : StrongKGRHSlice k L)
    {s : ℂ} (hs : 1 < s.re) :
    logDerivative H s =
      (L.totient : ℂ) * kingsPrimeSeries k L s := by
  have hL : L ≠ 0 := by omega
  have habsc := kingsEulerCoeff_abscissa_le_one k L
  have hstrict :
      LSeries.abscissaOfAbsConv (kingsEulerCoeff k L) < s.re :=
    habsc.trans_lt (by exact_mod_cast hs)
  have hLS := LSeries_hasDerivAt (s := s) hstrict
  have hF := HasDerivAt.const_mul (L.totient : ℂ) hLS
  have hExp := hF.cexp
  have hopen : IsOpen {z : ℂ | 1 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hnear :
      H.K =ᶠ[nhds s]
        (fun z : ℂ =>
          Complex.exp ((L.totient : ℂ) * LSeries (kingsEulerCoeff k L) z)) := by
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact H.eulerProduct z hz
  have hderivK :
      deriv H.K s =
        Complex.exp ((L.totient : ℂ) * LSeries (kingsEulerCoeff k L) s) *
          ((L.totient : ℂ) *
            (-LSeries (LSeries.logMul (kingsEulerCoeff k L)) s)) := by
    rw [hnear.deriv_eq]
    exact hExp.deriv
  have hKval := H.eulerProduct s hs
  unfold logDerivative kingsPrimeSeries
  rw [hKval, hderivK]
  field_simp [Complex.exp_ne_zero]
  simp [kingsPrimeCoeff, hL]

end AttackOnZetaSeriousCandidateKGRH
