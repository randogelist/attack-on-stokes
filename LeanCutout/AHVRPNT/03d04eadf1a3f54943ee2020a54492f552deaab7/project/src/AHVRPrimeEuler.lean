import AHVRPrimeArithmetic
import AHVRPrimeCutoffRate
import AHVRCharacterCompletion
import RiemannHypothesis.Xi.Entire

/-! Identification of the absolutely convergent initial Euler formula for the
normalized character response, including the regularization of the principal pole. -/
noncomputable section
open Complex Filter
open AHVR.Character (poleFactor)
open scoped Topology
namespace AHVR.PrimeReconstruction

private def archShift {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact if χ.Even then 0 else 1

private theorem gammaFactor_eq_shift {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    χ.gammaFactor s = Gammaℝ (s + archShift χ) := by
  classical
  by_cases h : χ.Even <;> simp [DirichletCharacter.gammaFactor, archShift, h]

private theorem archShift_re_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) :
    0 ≤ (archShift χ).re := by
  classical
  by_cases h : χ.Even <;> simp [archShift, h]

private theorem completion_euler_factorization {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) {s : ℂ} (hs : 1 < s.re) :
    Character.completion χ s =
      poleFactor q s * (q : ℂ) ^ (s / 2) *
      Gammaℝ (s + archShift χ) * χ.LFunction s := by
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
  rw [Character.completion_eq_factor_mul_LFunction χ hp (zero_lt_one.trans hs) h1,
    Character.completionFactor, gammaFactor_eq_shift]

/-- The absolutely convergent Euler half-plane gives nonvanishing of every
factor in the completed L-function, including the principal pole correction. -/
theorem completion_ne_zero_of_one_lt_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) {s : ℂ} (hs : 1 < s.re) :
    Character.completion χ s ≠ 0 := by
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hpos := zero_lt_one.trans hs
  rw [Character.completion_eq_factor_mul_LFunction χ hp hpos h1]
  exact mul_ne_zero (Character.completionFactor_ne_zero χ hpos h1)
    (χ.LFunction_ne_zero_of_one_le_re (.inr h1) hs.le)

/-- Product rule written so logarithmic derivatives add while accumulating factors. -/
private theorem product_response {f g : ℂ → ℂ} {s u v : ℂ}
    (hf : HasDerivAt f (f s * u) s) (hg : HasDerivAt g (g s * v) s) :
    HasDerivAt (fun z => f z * g z) ((f s * g s) * (u + v)) s := by
  exact (hf.mul hg).congr_deriv (by ring)

theorem gamma_analyticAt_of_re_pos {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ Complex.Gamma z := by
  apply DifferentiableOn.analyticOnNhd (s := {w : ℂ | 0 < w.re}) _
    (isOpen_lt continuous_const Complex.continuous_re) z hz
  intro w hw
  exact (Complex.differentiableAt_Gamma w fun m hm =>
    Complex.Gamma_ne_zero_of_re_pos hw ((Complex.Gamma_eq_zero_iff w).mpr ⟨m, hm⟩)).differentiableWithinAt

private theorem gammaR_response {s k : ℂ} (hs : 0 < (s + k).re) :
    HasDerivAt (fun z : ℂ => Gammaℝ (z + k))
      (Gammaℝ (s + k) * (-(Real.log Real.pi : ℂ) / 2 + Complex.digamma ((s + k) / 2) / 2)) s := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpos : 0 < ((s + k) / 2).re := by rw [Complex.div_ofNat_re]; positivity
  have hgD := (gamma_analyticAt_of_re_pos hpos).differentiableAt
  have harg : HasDerivAt (fun z : ℂ => (z + k) / 2) (1 / 2) s :=
    ((hasDerivAt_id s).add_const k).div_const 2
  have hneg : HasDerivAt (fun z : ℂ => -(z + k) / 2) (-1 / 2) s :=
    ((hasDerivAt_id s).add_const k).neg.div_const 2
  have h1 : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ (-(z+k)/2))
      ((Real.pi : ℂ) ^ (-(s+k)/2) * (-(Real.log Real.pi : ℂ) / 2)) s := by
    apply (hneg.const_cpow (Or.inl hpi)).congr_deriv
    rw [Complex.ofReal_log Real.pi_pos.le]; ring
  have h2 : HasDerivAt (fun z : ℂ => Complex.Gamma ((z+k)/2))
      (Complex.Gamma ((s+k)/2) * (Complex.digamma ((s+k)/2) / 2)) s := by
    apply (hgD.hasDerivAt.comp s harg).congr_deriv
    change deriv Complex.Gamma ((s+k)/2) * (1/2) =
      Complex.Gamma ((s+k)/2) * ((deriv Complex.Gamma ((s+k)/2) / Complex.Gamma ((s+k)/2)) / 2)
    field_simp [Complex.Gamma_ne_zero_of_re_pos hpos] <;> ring
  exact product_response h1 h2

private theorem poleFactor_response (q : ℕ) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    HasDerivAt (poleFactor q)
      (poleFactor q s * (if q = 1 then s⁻¹ + 1 / (s - 1) else 0)) s := by
  change HasDerivAt (fun z => poleFactor q z) _ s
  by_cases hq : q = 1
  · simp only [poleFactor, if_pos hq]
    apply (((hasDerivAt_id' s).const_mul (1 / 2 : ℂ)).mul ((hasDerivAt_id' s).sub_const 1)).congr_deriv
    field_simp [hs0, sub_ne_zero.mpr hs1] <;> ring
  · simpa only [poleFactor, if_neg hq, mul_zero] using hasDerivAt_const s (1 : ℂ)

/-- On the initial half-plane the logarithmic derivative of the entire completion
splits into the ordinary logarithmic derivative, the conductor/Gamma correction,
and the compensating principal pole. -/
theorem characterResponse_euler {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {s : ℂ} (hs : 1 < s.re) :
    characterResponse χ s = completionCorrection χ s +
      deriv χ.LFunction s / χ.LFunction s + (if q = 1 then 1 / (s - 1) else 0) := by
  classical
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hA : HasDerivAt (fun z : ℂ => (q : ℂ) ^ (z / 2))
      ((q : ℂ) ^ (s / 2) * ((Real.log (q : ℝ) : ℂ) / 2)) s := by
    apply (((hasDerivAt_id' s).div_const (2 : ℂ)).const_cpow
      (Or.inl (NeZero.ne (q : ℂ)))).congr_deriv
    rw [Complex.ofReal_log hq.le, Complex.ofReal_natCast]; ring
  have hsr : 0 < (s + archShift χ).re := by
    rw [Complex.add_re]; linarith [archShift_re_nonneg χ]
  have hnL := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hs1) hs.le
  have hL : HasDerivAt χ.LFunction
      (χ.LFunction s * (deriv χ.LFunction s / χ.LFunction s)) s := by
    apply (DirichletCharacter.differentiableAt_LFunction χ s (Or.inl hs1)).hasDerivAt.congr_deriv
    field_simp [hnL] <;> ring
  have hd := product_response (product_response (product_response
    (poleFactor_response q hs0 hs1) hA) (gammaR_response hsr)) hL
  have hU : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have hlocal : Character.completion χ =ᶠ[𝓝 s] (fun z =>
      poleFactor q z * (q : ℂ) ^ (z / 2) * Gammaℝ (z + archShift χ) * χ.LFunction z) := by
    filter_upwards [hU] with z hz using completion_euler_factorization χ hp hz
  have hd' := (hd.congr_of_eventuallyEq hlocal).deriv
  change deriv (Character.completion χ) s / Character.completion χ s = _
  rw [hd', completion_euler_factorization χ hp hs]
  have hnot := completion_ne_zero_of_one_lt_re χ hp hs
  rw [completion_euler_factorization χ hp hs] at hnot
  rw [mul_div_cancel_left₀ _ hnot]
  simp only [completionCorrection, archShift, Real.log_div hq.ne' Real.pi_ne_zero, Complex.ofReal_sub]
  by_cases hq1 : q = 1
  · simp only [if_pos hq1]; ring
  · simp only [if_neg hq1]; ring

theorem correctedResponse_tendsto_euler {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun X => completionCorrection χ s - correctedPrimeSum χ X s) atTop
      (𝓝 (characterResponse χ s)) := by
  have h := (tendsto_const_nhds (x := completionCorrection χ s)).sub
    (correctedPrimeSum_tendsto_right χ hs)
  rw [characterResponse_euler χ hp hs]
  convert h using 2 <;> ring

def exactResponse {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ) (t : ℝ) : ℝ :=
  (characterResponse χ (responsePoint X t)).re

/-- The quantitative arithmetic input. This bound is on the actual finite twisted
von Mangoldt sum, uniformly over compact sets of heights. The exponent 5 gives
(log X)^(5/2) * exp(-√log X). The constant may depend on the character and K. -/
def BoundaryPrimeEstimate {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ K : Set ℝ, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ X : ℕ in atTop, ∀ t ∈ K,
      |approxResponse χ X t - exactResponse χ X t| ≤ C * primeTailRate 5 X

end AHVR.PrimeReconstruction
