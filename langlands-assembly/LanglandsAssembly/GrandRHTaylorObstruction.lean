import LanglandsAssembly.GrandRHPrimeTail
import LanglandsAssembly.GrandRHCayleyGeometry

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped ENNReal NNReal Topology

namespace LanglandsAssembly
namespace GrandRHTaylorObstruction

open GrandRHArithmeticSkeleton GrandRHAxiomTransport GrandRHPrimeTail

/-!
# Taylor obstruction from holomorphic ODE uniqueness

The actual logarithmic derivative is used, not a separately postulated
spectral function. A geometric coefficient bound on a disk extending
past a zero would analytically continue F'/F through that zero.
The identity theorem and analytic order then give a contradiction.
No new custom axiom or RH inhabitant is declared.
-/

/-- A holomorphic solution of F'=F*G cannot have a zero on a connected
open disk if it is nonzero at its center. -/
theorem analyticODE_zeroFree (F G : ℂ → ℂ) (r : ℝ)
    (hr : 0 < r)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 r))
    (hG : AnalyticOnNhd ℂ G (Metric.ball 0 r))
    (h0 : F 0 ≠ 0)
    (hODE : Set.EqOn (deriv F) (F * G) (Metric.ball 0 r)) :
    ∀ z ∈ Metric.ball (0 : ℂ) r, F z ≠ 0 := by
  have hc : IsPreconnected (Metric.ball (0 : ℂ) r) :=
    (convex_ball (0 : ℂ) r).isPreconnected
  intro z hz hzero
  have hfinite : analyticOrderAt F z ≠ ⊤ := by
    intro ht
    have hgerm : F =ᶠ[𝓝 z] (0 : ℂ → ℂ) :=
      analyticOrderAt_eq_top.mp ht
    have hall := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hz hgerm
    exact h0 (hall (Metric.mem_ball_self hr))
  have hgerm : deriv F =ᶠ[𝓝 z] F * G := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
    exact hODE hy
  have hge : analyticOrderAt F z ≤ analyticOrderAt (deriv F) z := by
    rw [analyticOrderAt_congr hgerm, analyticOrderAt_mul (hF z hz) (hG z hz)]
    exact le_self_add
  have heq : analyticOrderAt (deriv F) z + 1 = analyticOrderAt F z := by
    simpa [hzero] using (hF z hz).analyticOrderAt_deriv_add_one
  have hd : analyticOrderAt (deriv F) z ≠ ⊤ := by
    intro ht
    apply hfinite
    rw [← heq, ht]
    simp
  have hlt : analyticOrderAt (deriv F) z < analyticOrderAt F z := by
    rw [← heq]
    exact (ENat.lt_add_one_iff hd).2 le_rfl
  exact (not_lt_of_ge hge) hlt

def logarithmicTaylor (F : ℂ → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k (fun w : ℂ => deriv F w / F w) 0 / (Nat.factorial k : ℂ)

def logarithmicSeries (F : ℂ → ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (logarithmicTaylor F)

/-- A bound for the actual scalar Taylor coefficients gives a lower
bound for the Mathlib multilinear convergence radius. -/
theorem radius_ge_of_coefficientBound (F : ℂ → ℂ) (r : ℝ≥0) (C : ℝ)
    (h : ∀ k : ℕ, ‖logarithmicTaylor F k‖ * (r : ℝ) ^ k ≤ C) :
    (r : ℝ≥0∞) ≤ (logarithmicSeries F).radius := by
  apply (logarithmicSeries F).le_radius_of_bound C
  intro k
  simpa only [logarithmicSeries, FormalMultilinearSeries.ofScalars_norm] using h k

/-- Nonvanishing follows on every disk of radius r on which the actual
Taylor coefficients have a uniform weighted bound. The Taylor germ at
zero is supplied by Mathlib, not a new identity axiom. -/
theorem zeroFree_of_logarithmicCoefficientBound (F : ℂ → ℂ)
    (r : ℝ≥0) (C : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (h0 : F 0 ≠ 0)
    (h : ∀ k : ℕ, ‖logarithmicTaylor F k‖ * (r : ℝ) ^ k ≤ C) :
    ∀ z ∈ Metric.ball (0 : ℂ) (r : ℝ), F z ≠ 0 := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := logarithmicSeries F
  let G : ℂ → ℂ := p.sum
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast hr
  have hrle : (r : ℝ) ≤ 1 := by exact_mod_cast hr1
  have hFr : AnalyticOnNhd ℂ F (Metric.ball 0 (r : ℝ)) := by
    intro z hz
    exact hF z (Metric.ball_subset_ball hrle hz)
  have hF0 : AnalyticAt ℂ F 0 := hF 0 (Metric.mem_ball_self (by norm_num))
  have hp : HasFPowerSeriesAt (fun w : ℂ => deriv F w / F w) p 0 := by
    have ha : AnalyticAt ℂ (fun w : ℂ => deriv F w / F w) 0 :=
      hF0.deriv.div hF0 h0
    exact ha.hasFPowerSeriesAt
  have hrad : (r : ℝ≥0∞) ≤ p.radius := radius_ge_of_coefficientBound F r C h
  have hGball : HasFPowerSeriesOnBall G p 0 (r : ℝ≥0∞) :=
    (p.hasFPowerSeriesOnBall hp.radius_pos).mono (by exact_mod_cast hr) hrad
  have hGr : AnalyticOnNhd ℂ G (Metric.ball 0 (r : ℝ)) := by
    simpa only [Metric.eball_coe] using hGball.analyticOnNhd
  have hlocal : G =ᶠ[𝓝 (0 : ℂ)] (fun w : ℂ => deriv F w / F w) := by
    filter_upwards [hp.eventually_hasSum] with w hw
    change (∑' n : ℕ, p n (fun _ : Fin n => w)) = deriv F w / F w
    simpa only [zero_add] using hw.tsum_eq
  have hne : ∀ᶠ w in 𝓝 (0 : ℂ), F w ≠ 0 := by
    have hm : ({(0 : ℂ)}ᶜ : Set ℂ) ∈ 𝓝 (F 0) :=
      isOpen_compl_singleton.mem_nhds (by simpa using h0)
    exact hF0.continuousAt hm
  have hlocalODE : deriv F =ᶠ[𝓝 (0 : ℂ)] F * G := by
    filter_upwards [hlocal, hne] with w hw hwn
    change deriv F w = F w * G w
    change G w = deriv F w / F w at hw
    rw [hw]
    field_simp [hwn] <;> ring
  have hc : IsPreconnected (Metric.ball (0 : ℂ) (r : ℝ)) :=
    (convex_ball (0 : ℂ) (r : ℝ)).isPreconnected
  have hODE : Set.EqOn (deriv F) (F * G) (Metric.ball 0 (r : ℝ)) :=
    hFr.deriv.eqOn_of_preconnected_of_eventuallyEq (hFr.mul hGr) hc
      (Metric.mem_ball_self hr0) hlocalODE
  exact analyticODE_zeroFree F G (r : ℝ) hr0 hFr hGr h0 hODE

/-- Explicit obstruction at any disk zero. The base is the reciprocal of
the radius halfway between the zero's modulus and the unit circle. -/
theorem logarithmicTaylor_obstruction_of_diskZero (F : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1)) (h0 : F 0 ≠ 0)
    (z : ℂ) (hz : ‖z‖ < 1) (hzero : F z = 0) :
    ∃ b : ℝ, 1 < b ∧ ∀ C : ℝ, 0 ≤ C →
      ∃ k : ℕ, C * b ^ k < ‖logarithmicTaylor F k‖ := by
  let r : ℝ≥0 := ⟨(1 + ‖z‖) / 2, by positivity⟩
  have hr0 : 0 < (r : ℝ) := by
    change 0 < (1 + ‖z‖) / 2
    linarith [norm_nonneg z]
  have hr1 : (r : ℝ) < 1 := by
    change (1 + ‖z‖) / 2 < 1
    linarith
  have hzr : ‖z‖ < (r : ℝ) := by
    change ‖z‖ < (1 + ‖z‖) / 2
    linarith
  let b : ℝ := 1 / (r : ℝ)
  have hbr : b * (r : ℝ) = 1 := by
    dsimp [b]
    exact div_mul_cancel₀ _ (ne_of_gt hr0)
  have hb : 1 < b := by
    dsimp [b]
    exact (lt_div_iff₀ hr0).2 (by simpa using hr1)
  refine ⟨b, hb, ?_⟩
  intro C hC
  by_contra! hbound
  have hweight : ∀ k : ℕ, ‖logarithmicTaylor F k‖ * (r : ℝ) ^ k ≤ C := by
    intro k
    calc
      _ ≤ (C * b ^ k) * (r : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (hbound k) (pow_nonneg hr0.le k)
      _ = C * (b * (r : ℝ)) ^ k := by rw [mul_pow]; ring
      _ = C := by rw [hbr, one_pow, mul_one]
  have hr : 0 < r := by exact_mod_cast hr0
  have hrl : r ≤ 1 := by exact_mod_cast hr1.le
  have hmem : z ∈ Metric.ball (0 : ℂ) (r : ℝ) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hzr
  exact (zeroFree_of_logarithmicCoefficientBound F r C hr hrl hF h0 hweight z hmem) hzero

/-! Exact automorphic specialization of the scalar obstruction. -/

def cayleyRegularized (A : AutomorphicData) (D : A.Datum) (w : ℂ) : ℂ :=
  regularizedL A D (primeCayley w)

theorem logarithmicTaylor_eq_registered (A : AutomorphicData) (D : A.Datum)
    (k : ℕ) : logarithmicTaylor (cayleyRegularized A D) k =
      taylorCoefficient A D k := rfl

/-- Ordinary analytic data: pole-regularized disk holomorphy, nonzero
initial center and exact geometric readout of a right-half zero.
The readout is supplied by inverse Cayley geometry, not by RH. -/
structure CayleyAnalyticData (A : AutomorphicData) : Prop where
  analytic : ∀ D : A.Datum, AnalyticOnNhd ℂ (cayleyRegularized A D) (Metric.ball 0 1)
  centerNonzero : ∀ D : A.Datum, cayleyRegularized A D 0 ≠ 0
  rightZeroReadout : ∀ (D : A.Datum) (ρ : ℂ), NontrivialZero A D ρ →
    (1 : ℝ) / 2 < ρ.re →
    ∃ w : ℂ, ‖w‖ < 1 ∧ cayleyRegularized A D w = 0

/-- The earlier external TaylorObstruction is a theorem of this explicit
holomorphic setup and Mathlib's native order and identity principles. -/
theorem taylorObstruction_of_cayleyAnalytic (A : AutomorphicData)
    (P : CayleyAnalyticData A) : TaylorObstruction A := by
  intro D ρ hρ hright
  obtain ⟨w, hw, hzero⟩ := P.rightZeroReadout D ρ hρ hright
  simpa only [logarithmicTaylor_eq_registered] using
    logarithmicTaylor_obstruction_of_diskZero (cayleyRegularized A D)
      (P.analytic D) (P.centerNonzero D) w hw hzero

theorem GRAND_RH_COMPLETED_FROM_REGISTERED_HVR_AND_ANALYTIC_DATA
    (A : AutomorphicData) (C : CompletedData A) (U : CompletedAutomorphicUniverse)
    (coverage : ExactCompletedCoverage C U)
    (I : PrimeLaguerreIdentity A) (P : AbsolutePrimeMomentSummability A)
    (E : LaguerreTailEnvelope A) (H : CayleyAnalyticData A)
    (h : AutomorphicHVRTransfer A registeredHVR) :
    GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_REGISTERED_HVR_AND_PRIME_MOMENT A C U coverage I P E
    (taylorObstruction_of_cayleyAnalytic A H) h


/-- Only holomorphy and nonvanishing at the fixed Cayley center are
needed to construct the prior Cayley analytical provider. -/
def cayleyAnalyticData_of_holomorphy (A : AutomorphicData)
    (h : ∀ D : A.Datum, AnalyticOnNhd ℂ (cayleyRegularized A D) (Metric.ball 0 1))
    (h0 : ∀ D : A.Datum, cayleyRegularized A D 0 ≠ 0) :
    CayleyAnalyticData A where
  analytic := h
  centerNonzero := h0
  rightZeroReadout := fun D ρ hz hr =>
    GrandRHCayleyGeometry.rightZeroReadout_native A D ρ hz hr

theorem taylorObstruction_of_holomorphy (A : AutomorphicData)
    (h : ∀ D : A.Datum, AnalyticOnNhd ℂ (cayleyRegularized A D) (Metric.ball 0 1))
    (h0 : ∀ D : A.Datum, cayleyRegularized A D 0 ≠ 0) :
    TaylorObstruction A :=
  taylorObstruction_of_cayleyAnalytic A (cayleyAnalyticData_of_holomorphy A h h0)

end GrandRHTaylorObstruction
end LanglandsAssembly
