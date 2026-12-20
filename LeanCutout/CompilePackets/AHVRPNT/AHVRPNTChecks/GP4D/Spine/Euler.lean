import AHVRPNTChecks.GP4D.Spine.Moments
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Abel

/-! A direct Euler-domain version of A26. Work with the cutoff limit in
eulerGermValue itself. We need Gamma to be nonzero only at positive real part. -/

noncomputable section
open Filter
open scoped Topology

namespace AHVR.PrimeReconstruction.GP4D

variable {q : ℕ}

private theorem digamma_analytic {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ Complex.digamma z := by
  have hd : DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} := by
    intro w hw
    change 0 < w.re at hw
    apply DifferentiableAt.differentiableWithinAt
    apply Complex.differentiableAt_Gamma
    intro m he
    rw [he, Complex.neg_re, Complex.natCast_re] at hw
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have h : AnalyticAt ℂ Complex.Gamma z := hd.analyticAt (hopen.mem_nhds hz)
  change AnalyticAt ℂ (fun w : ℂ => deriv Complex.Gamma w / Complex.Gamma w) z
  exact h.deriv.div h (Complex.Gamma_ne_zero_of_re_pos hz)

/-- Analyticity of the actual conductor, Gamma and pole correction at the Euler point. -/
theorem analyticAt_eulerCorrection (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    AnalyticAt ℂ (eulerCorrection χ) s := by
  classical
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  let κ : ℂ := if χ.Even then 0 else 1
  let u : ℂ → ℂ := fun z => (z + κ) / 2
  have hk : 0 ≤ κ.re := by
    by_cases h : χ.Even <;> simp [κ, h]
  have hu : 0 < (u s).re := by
    simp only [u, Complex.div_ofNat_re, Complex.add_re]
    linarith
  have hid : AnalyticAt ℂ (fun z : ℂ => z) s := analyticAt_id
  have hone : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) s := analyticAt_const
  have ha : AnalyticAt ℂ u s :=
    (hid.add (analyticAt_const (v := κ))).div_const (c := (2 : ℂ))
  have hd : AnalyticAt ℂ (fun z => Complex.digamma (u z) / 2) s :=
    ((digamma_analytic hu).comp (f := u) ha).div_const (c := (2 : ℂ))
  have hinv : AnalyticAt ℂ (fun z : ℂ => if q = 1 then z⁻¹ else 0) s := by
    by_cases h : q = 1
    · simp only [if_pos h]
      exact hid.inv hs0
    · simp only [if_neg h]
      exact analyticAt_const
  have hpole : AnalyticAt ℂ (fun z : ℂ => if q = 1 then 1 / (z - 1) else 0) s := by
    by_cases h : q = 1
    · simp only [if_pos h]
      exact hone.div (hid.sub hone) (sub_ne_zero.mpr hs1)
    · simp only [if_neg h]
      exact analyticAt_const
  have hc : AnalyticAt ℂ
      (fun _ : ℂ => (Real.log ((q : ℝ) / Real.pi) : ℂ) / 2) s := analyticAt_const
  exact ((hinv.add hc).add hd).add hpole

/-- The order-zero prime sum and the integral are taken to the same cutoff X. -/
theorem cutoff_euler_limit (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun X : ℕ => completionCorrection χ s - correctedPrimeSum χ X s)
      atTop (𝓝 (eulerCorrection χ s - primePowerMoment χ 0 s)) := by
  have hsum : HasSum (LSeries.term (twistCoeff χ) s) (primePowerMoment χ 0 s) := by
    rw [moment_zero_eq]
    exact (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs).hasSum
  have hp : Tendsto (fun X : ℕ => primeSum χ X s) atTop (𝓝 (primePowerMoment χ 0 s)) :=
    hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hc : Tendsto (fun X : ℕ => correctedPrimeSum χ X s) atTop
      (𝓝 (primePowerMoment χ 0 s - (if q = 1 then 1 / (s - 1) else 0))) := by
    by_cases hq : q = 1
    · simpa only [correctedPrimeSum, if_pos hq] using hp.sub (primeIntegral_tendsto hs)
    · simpa only [correctedPrimeSum, if_neg hq, sub_zero] using hp
  have he : eulerCorrection χ s - primePowerMoment χ 0 s =
      completionCorrection χ s -
        (primePowerMoment χ 0 s - (if q = 1 then 1 / (s - 1) else 0)) := by
    unfold eulerCorrection
    abel
  rw [he]
  exact (tendsto_const_nhds (x := completionCorrection χ s)).sub hc

/-- A26 in Cartesian form, obtained by differentiating an equality of germs. -/
theorem eulerGerm_eq_laplaceJet (χ : DirichletCharacter ℂ q)
    (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    iteratedDeriv k (eulerGermValue χ) s =
      iteratedDeriv k (eulerCorrection χ) s - laplaceJet (primePowerMoment χ 0) s k := by
  have hopen : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have hloc : eulerGermValue χ =ᶠ[𝓝 s] (eulerCorrection χ - primePowerMoment χ 0) := by
    filter_upwards [hopen] with z hz
    exact (cutoff_euler_limit χ hz).limUnder_eq
  have hc := analyticAt_eulerCorrection χ hs
  have hm := analyticAt_moment_zero χ hs
  rw [hloc.iteratedDeriv_eq k, iteratedDeriv_sub hc.contDiffAt hm.contDiffAt, laplaceJet_eq hm k]

/-- Same normalization as A26, with no primitivity premise. -/
theorem eulerGerm_eq_moment (χ : DirichletCharacter ℂ q)
    (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    iteratedDeriv k (eulerGermValue χ) s =
      iteratedDeriv k (eulerCorrection χ) s - (-1 : ℂ) ^ k * primePowerMoment χ k s := by
  rw [eulerGerm_eq_laplaceJet χ k hs, laplaceJet_moment χ k hs]

end AHVR.PrimeReconstruction.GP4D
