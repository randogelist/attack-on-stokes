import AHVRPrimeMoments
import AHVRPNTChecks.GP4D.Spine.Cartesian

/-! Exact GP moments on the Euler half-plane. No analytic continuation,
primitivity, or nonvanishing hypothesis enters this calculation. -/

noncomputable section
open Filter
open scoped Topology

namespace AHVR.PrimeReconstruction.GP4D

/-- The unsigned, normalized Cartesian readout of a complex analytic profile. -/
def laplaceJet (f : ℂ → ℂ) (s : ℂ) (k : ℕ) : ℂ :=
  (laplacian^[k] (lift4 s f)) 0 / ((k + 1).factorial : ℂ)

theorem laplaceJet_eq {s : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f s) (k : ℕ) :
    laplaceJet f s k = iteratedDeriv k f s := by
  have hn : ((k + 1).factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (k + 1)
  rw [laplaceJet, laplacian_iterate_lift s f k hf, radial_iterate_center hf k,
    mul_div_cancel_left₀ _ hn]

-- The original comparison lemmas in AHVRPrimeMoments are private.
private theorem logMul_iterate (a : ℕ → ℂ) (k n : ℕ) :
    (LSeries.logMul^[k] a) n = Complex.log (n : ℂ) ^ k * a n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change Complex.log (n : ℂ) * (LSeries.logMul^[k] a) n = _
    rw [ih, pow_succ]
    ring

private theorem weightedCoefficients {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ) :
    logWeightedCoeff χ k = LSeries.logMul^[k] (twistCoeff χ) :=
  funext fun n => (logMul_iterate (twistCoeff χ) k n).symm

private theorem eulerAbscissa {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries.abscissaOfAbsConv (twistCoeff χ) < s.re := by
  have h : LSeries.abscissaOfAbsConv (twistCoeff χ) ≤ ((1 : ℝ) : EReal) := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro y hy
    exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (s := (y : ℂ)) hy
  exact h.trans_lt (by exact_mod_cast hs)

variable {q : ℕ}

/-- Identification of the zeroth moment as a function, before differentiation. -/
theorem moment_zero_eq (χ : DirichletCharacter ℂ q) :
    primePowerMoment χ 0 = LSeries (twistCoeff χ) := by
  have hw : logWeightedCoeff χ 0 = twistCoeff χ := by
    funext n
    simp [logWeightedCoeff]
  funext s
  rw [primePowerMoment, hw] <;> rfl

theorem analyticAt_moment_zero (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    AnalyticAt ℂ (primePowerMoment χ 0) s := by
  rw [moment_zero_eq]
  exact LSeries_analyticOnNhd (twistCoeff χ) s (eulerAbscissa χ hs)

theorem deriv_moment_zero (χ : DirichletCharacter ℂ q) (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    iteratedDeriv k (primePowerMoment χ 0) s =
      (-1 : ℂ) ^ k * primePowerMoment χ k s := by
  rw [moment_zero_eq, LSeries_iteratedDeriv k (eulerAbscissa χ hs),
    primePowerMoment, weightedCoefficients χ k] <;> rfl

theorem laplaceJet_moment (χ : DirichletCharacter ℂ q) (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    laplaceJet (primePowerMoment χ 0) s k =
      (-1 : ℂ) ^ k * primePowerMoment χ k s :=
  (laplaceJet_eq (analyticAt_moment_zero χ hs) k).trans (deriv_moment_zero χ k hs)

theorem moment_zero_principal {s : ℂ} (hs : 1 < s.re) :
    primePowerMoment (1 : DirichletCharacter ℂ 1) 0 s =
      -deriv riemannZeta s / riemannZeta s := by
  let χ : DirichletCharacter ℂ 1 := 1
  have hL : LSeries (twistCoeff χ) s = -deriv χ.LFunction s / χ.LFunction s := by
    rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  rw [moment_zero_eq]
  simpa only [DirichletCharacter.LFunction_modOne_eq] using hL

/-- Local equality of the two analytic profiles suffices for all Cartesian orders. -/
theorem laplaceJet_congr {f g : ℂ → ℂ} {s : ℂ} (hf : AnalyticAt ℂ f s)
    (h : f =ᶠ[𝓝 s] g) (k : ℕ) : laplaceJet f s k = laplaceJet g s k := by
  rw [laplaceJet_eq hf k, laplaceJet_eq (hf.congr h) k, h.iteratedDeriv_eq k]

/-- The signed Cartesian moment formula. The two signs are the Laplacian
sign and the sign from differentiating n^(-s). -/
theorem primePowerMoment_eq_laplacian (χ : DirichletCharacter ℂ q)
    (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    primePowerMoment χ k s =
      (-1 : ℂ) ^ k * (laplacian^[k] (lift4 s (primePowerMoment χ 0))) 0 /
        ((k + 1).factorial : ℂ) := by
  rw [mul_div_assoc]
  change primePowerMoment χ k s = (-1 : ℂ) ^ k * laplaceJet (primePowerMoment χ 0) s k
  rw [laplaceJet_moment χ k hs, ← mul_assoc, ← mul_pow]
  simp

/-- A24 and A25, now with the Cartesian expression as the actual sum. -/
theorem hasSum_laplacian (χ : DirichletCharacter ℂ q) (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (LSeries.term (logWeightedCoeff χ k) s)
      ((-1 : ℂ) ^ k * (laplacian^[k] (lift4 s (primePowerMoment χ 0))) 0 /
        ((k + 1).factorial : ℂ)) ∧
    Summable (fun n : ℕ => ‖LSeries.term (logWeightedCoeff χ k) s n‖) := by
  rw [← primePowerMoment_eq_laplacian χ k hs]
  exact ⟨hasSum_primePowerMoment χ k hs, primePowerMoment_summable_norm χ k hs⟩

/-- Finite cutoffs through X converge to the signed Cartesian readout. -/
theorem cutoff_tendsto_laplacian (χ : DirichletCharacter ℂ q)
    (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun X : ℕ => ∑ n ∈ Finset.range (X + 1), LSeries.term (logWeightedCoeff χ k) s n)
      atTop (𝓝 ((-1 : ℂ) ^ k * (laplacian^[k] (lift4 s (primePowerMoment χ 0))) 0 /
        ((k + 1).factorial : ℂ))) :=
  (hasSum_laplacian χ k hs).1.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

end AHVR.PrimeReconstruction.GP4D
