import KTheta6N.Spine.KTHETA_FIVE_ENDPOINTS_STAGE2
import KTheta6N.Spine.KThetaStage3PNT

/-!
# Small-prime asymptotics for the exact compact family

This module discharges the prime-mass premise in `Stage2.SmallCore`.
The local coefficient/content estimate remains an explicit hypothesis of
`small_rate_of_content`.  No new axiom or local Lean execution is used.

The elementary `sqrt * log = o(id)` argument is adapted from the source
of PrimeNumberTheoremAnd.Consequences; it uses only Mathlib theorems.
The sole prime-number-theorem input is the separately packaged theorem
`KTheta.Stage3.pnt`.
-/

namespace KTheta.Stage3.Small

open Filter Asymptotics Real
open scoped Topology BigOperators

noncomputable section

/-- The square-root prime-power error is strictly sublinear. -/
theorem sqrt_mul_log_isLittleO :
    (fun x : ℝ => Real.sqrt x * Real.log x) =o[atTop] (fun x : ℝ => x) := by
  exact _root_.isLittleO_sqrt_mul_log

/-- An eventual bound for exactly the finite error occurring in SmallCore. -/
theorem primePowerError_sublinear (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.sqrt (34*n+2) : ℝ) * Real.log ((34*n+2 : ℕ) : ℝ)
        ≤ δ * (n : ℝ) := by
  have hsmall := sqrt_mul_log_isLittleO.def (show 0 < δ/36 by positivity)
  obtain ⟨Y, hY⟩ := eventually_atTop.mp hsmall
  obtain ⟨N, hN⟩ := exists_nat_ge Y
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ)]
    with n hn hn1
  let x : ℝ := ((34*n+2 : ℕ) : ℝ)
  have hx : x = 34*(n : ℝ)+2 := by simp [x]
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hx1 : 1 ≤ x := by nlinarith only [hx, hn0]
  have hxY : Y ≤ x := by nlinarith only [hN, hnR, hn1R, hx]
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hroot : (Nat.sqrt (34*n+2) : ℝ) ≤ Real.sqrt x := by
    simpa only [x] using Real.nat_sqrt_le_real_sqrt (a := 34*n+2)
  have hcompare := mul_le_mul_of_nonneg_right hroot hlog
  have hestimate := hY x hxY
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx1
  have hprod0 : 0 ≤ Real.sqrt x * Real.log x :=
    mul_nonneg (Real.sqrt_nonneg x) hlog
  simp only [Real.norm_eq_abs, abs_of_nonneg hx0, abs_of_nonneg hprod0] at hestimate
  have hxle : x ≤ 36*(n : ℝ) := by nlinarith only [hx, hn1R]
  have hscale := mul_le_mul_of_nonneg_left hxle (show 0 ≤ δ/36 by positivity)
  change (Nat.sqrt (34*n+2) : ℝ) * Real.log x ≤ δ*(n : ℝ)
  nlinarith only [hcompare, hestimate, hscale]

/-- The prime-mass hypothesis follows from Chebyshev PNT and the proved
finite prime-power estimate; no local valuation hypothesis is used. -/
theorem primeMassUpper_of_thetaPNT (pnt : Stage2High.ThetaPNT) :
    Stage2.SmallCore.PrimeMassUpper := by
  intro δ hδ
  have hdiv : Tendsto (fun n : ℕ => ((n/108 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Nat.tendsto_div_const_atTop (by norm_num))
  have htheta := hdiv.eventually
    (Stage2High.theta_eventually_close pnt (show 0 < 54*δ by positivity))
  filter_upwards [htheta, primePowerError_sublinear (δ/2) (by positivity)]
    with n hθ herror
  have hcut : ((n/108 : ℕ) : ℝ) ≤ (n : ℝ)/108 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 108)]
    exact_mod_cast (Nat.div_mul_le_self n 108)
  have hθupper := (abs_le.mp hθ).2
  have hscale := mul_le_mul_of_nonneg_left hcut
    (show (0 : ℝ) ≤ 1+54*δ by positivity)
  have hθfinal : Chebyshev.theta ((n/108 : ℕ) : ℝ) ≤
      (1/108+δ/2)*(n : ℝ) := by
    nlinarith only [hθupper, hscale]
  have hfinite := Stage2.SmallCore.logarithmicMass_le n
  rw [Stage2.SmallCore.thetaWindow_eq] at hfinite
  nlinarith only [hfinite, hθfinal, herror]

/-- Unconditional prime-mass endpoint, with PNT supplied by its source package. -/
theorem primeMassUpper : Stage2.SmallCore.PrimeMassUpper :=
  primeMassUpper_of_thetaPNT KTheta.Stage3.pnt

/-- Only the local coefficient-to-content bound remains at this endpoint. -/
theorem small_rate_of_content (content : Stage2.SmallCore.ContentCostBound) :
    RateLower (fun n => Ledger.small n (Family.contentQ n)) (-(1/3 : ℝ)) :=
  Stage2.SmallCore.small_rate_of_content_and_prime_mass content primeMassUpper

end
end KTheta.Stage3.Small
