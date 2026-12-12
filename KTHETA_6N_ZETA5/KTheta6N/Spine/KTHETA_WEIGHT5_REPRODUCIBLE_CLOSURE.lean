import KTheta6N.Spine.KTCheck
import KTheta6N.Spine.KTGram
import KTheta6N.Spine.KTLedger
import KTheta6N.Spine.KTDetRow
import KTheta6N.Spine.KTCriterion
import KTheta6N.Spine.KThetaAnalyticBoxSound

/-!
# Compact weight-five certificate, stage one
Native Windows Lean 4.33.0 candidate. The finite checker, algebraic
normalization and conditional proof spine are provided below. The real
moment and asymptotic obligations are the fields of `KTheta.CompactRates`.
The conditional root does not certify their existence.
-/

open scoped BigOperators

/-! ## Conditional assembly and actual zeta endpoint -/

namespace KTheta

open Polynomial Filter
noncomputable section

abbrev xi : ℝ := (riemannZeta (5 : ℂ)).re

theorem actual_series : xi = (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ (5 : ℕ)).re := by
  simpa [xi] using congrArg Complex.re (zeta_nat_eq_tsum_of_gt_one (k := 5) (by decide))

def rawValue (n : ℕ) : ℝ := (Family.F n).eval₂ (algebraMap ℚ ℝ) xi
def primValue (n : ℕ) : ℝ := (Family.P n).eval₂ (algebraMap ℤ ℝ) xi

/-- Eventual epsilon formulation of the required one-sided quadratic estimates. -/
def RateUpper (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, f n ≤ (a+ε)*(n : ℝ)^2

def RateLower (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (a-ε)*(n : ℝ)^2 ≤ f n

/-- Exactly the compact-family semantic inputs still required by this stage.
The three prime ranges concern the positive content of the same rational
polynomial as the analytic estimate. No final irrationality assumption. -/
structure CompactRates (w : Witness) : Prop where
  positive : ∀ᶠ n : ℕ in atTop, 0 < rawValue n
  arch : RateUpper (fun n => Real.log (rawValue n)) (-(976/25 : ℝ))
  small : RateLower (fun n => Ledger.small n (Family.contentQ n)) (-(1/3 : ℝ))
  middle : RateLower (fun n => Ledger.mid n (Family.contentQ n)) ((bandRate w.shift : ℚ) : ℝ)
  high : RateLower (fun n => Ledger.high n (Family.contentQ n)) (-(145/4 : ℝ))

theorem margin_eq_real (w : Witness) :
    (margin w : ℝ) = (976/25 : ℝ) - 145/4 - 1/3 + (bandRate w.shift : ℝ) := by
  unfold margin
  rw [High.rate_exact]
  push_cast <;> ring

/-- Deterministic assembly on the specified primitive integer polynomial.
Any c strictly below the computed margin is available. -/
theorem estimate_of_rates {w : Witness} (rates : CompactRates w)
    {c : ℝ} (hc : c < (margin w : ℝ)) :
    Criterion.EstimateAt xi Family.P c := by
  let ε : ℝ := ((margin w : ℝ)-c)/8
  have he : 0 < ε := by dsimp [ε]; linarith
  unfold Criterion.EstimateAt
  filter_upwards [rates.positive, rates.arch ε he, rates.small ε he,
    rates.middle ε he, rates.high ε he, eventually_ge_atTop (1 : ℕ)]
    with n hraw hA hS hM hH hn
  have hnPos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnSq : 0 < (n : ℝ)^2 := sq_pos_of_pos hnPos
  have hF : Family.F n ≠ 0 := by
    intro hz
    simpa [rawValue, hz] using hraw
  have hq := Family.contentQ_pos n hF
  have hqr : 0 < (Family.contentQ n : ℝ) := by exact_mod_cast hq
  have hP : 0 < primValue n := Family.P_eval_pos n xi hraw
  have hval : rawValue n = (Family.contentQ n : ℝ) * primValue n := Family.eval_F_eq n xi
  have hlog : Real.log (rawValue n) = Real.log (Family.contentQ n : ℝ) +
      Real.log (primValue n) := by rw [hval, Real.log_mul hqr.ne' hP.ne']
  have hpSum := Ledger.sum_eq n (Family.contentQ n) hq
  have hcoeff : -(976/25 : ℝ)+ε - (-(1/3 : ℝ)-ε) -
      ((bandRate w.shift : ℝ)-ε) - (-(145/4 : ℝ)-ε) < -c := by
    dsimp [ε]
    linarith only [margin_eq_real w, hc]
  have hscaled := mul_lt_mul_of_pos_right hcoeff hnSq
  have hlt : Real.log (primValue n) < -c*(n : ℝ)^2 := by
    linarith only [hA, hS, hM, hH, hlog, hpSum, hscaled]
  refine ⟨Family.P_natDegree_le n, ?_, ?_⟩
  · exact hP
  · change primValue n < _
    calc
      primValue n = Real.exp (Real.log (primValue n)) := (Real.exp_log hP).symm
      _ < _ := Real.exp_lt_exp.mpr hlt

theorem compact_main_estimate_of_rates (rates : CompactRates frozen) :
    Criterion.MainEstimate xi Family.P := by
  apply estimate_of_rates rates
  rw [margin_frozen] <;> norm_num

theorem irrational_of_checked_of_rates {w : Witness} (accepted : check w = true)
    (rates : CompactRates w) : Irrational xi := by
  have hp : 0 < (margin w : ℝ) := by exact_mod_cast admitted_margin accepted
  have hc : 0 < (margin w : ℝ)/2 := by linarith
  exact Criterion.irrational_of_estimateAt xi Family.P hc
    (estimate_of_rates rates (by linarith : (margin w : ℝ)/2 < (margin w : ℝ)))

theorem irrational_actual_of_rates (rates : CompactRates frozen) :
    Irrational (riemannZeta (5 : ℂ)).re :=
  Criterion.irrational_of_mainEstimate xi Family.P (compact_main_estimate_of_rates rates)

/-- Existential checker interface. The accepted-witness-to-rates implication
is an explicit hypothesis pending the uniform analytic and arithmetic ports. -/
theorem irrational_of_exists_checked
    (soundRates : ∀ w : Witness, check w = true → CompactRates w)
    (h : ∃ w : Witness, check w = true) : Irrational xi := by
  obtain ⟨w, hw⟩ := h
  exact irrational_of_checked_of_rates hw (soundRates w hw)

theorem exists_checked : ∃ w : Witness, check w = true := ⟨frozen, check_frozen⟩

end
end KTheta
