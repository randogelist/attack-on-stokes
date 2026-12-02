import AHVRPrimeArithmetic
import AHVRPrimeRate

/-! Exact finite and infinite partial summation with the conductor-one pole
subtraction. The centered counting error is ψχ(t) − δχ t. Consequently the
constant at the lower endpoint is δχ. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace AHVR.PrimeReconstruction

def principalIndicator (q : ℕ) : ℂ := if q = 1 then 1 else 0

def psiSum {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, twistCoeff χ n

def psiError {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  psiSum χ t - principalIndicator q * (t : ℂ)

def mellinIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (t : ℝ) : ℂ :=
  psiError χ t * (t : ℂ) ^ (-(s + 1))

def fullMellin {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  principalIndicator q + s * ∫ t in Ioi (1 : ℝ), mellinIntegrand χ s t

theorem psiError_measurable {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Measurable (psiError χ) := by
  have h : Measurable (fun k : ℕ => ∑ n ∈ Finset.Icc 0 k, twistCoeff χ n) :=
    Measurable.of_discrete
  exact (h.comp Nat.measurable_floor).sub
    (measurable_const.mul Complex.continuous_ofReal.measurable)

theorem mellinIntegrand_measurable {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    Measurable (mellinIntegrand χ s) :=
  (psiError_measurable χ).mul (Complex.continuous_ofReal.measurable.pow measurable_const)

private theorem shiftPower (x : ℝ) (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ (-(s + 1)) * x = (x : ℂ) ^ (-s) := by
  have he : -(s + 1) + 1 = -s := by ring
  simpa only [he, Complex.cpow_one] using
    (Complex.cpow_add (-(s + 1)) 1 (Complex.ofReal_ne_zero.mpr hx.ne')).symm

private theorem mainTermIntegral (x : ℝ) (hx : 1 ≤ x) (s : ℂ) :
    (1 - s) * (∫ t in (1 : ℝ)..x, (t : ℂ) ^ (-s)) =
      (x : ℂ) ^ (-s) * x - 1 := by
  have hc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s)) (uIcc 1 x) := by
    rw [uIcc_of_le hx]
    intro t ht
    exact (Complex.continuousAt_ofReal_cpow_const t (-s)
      (Or.inr (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ uIcc 1 x) :
      HasDerivAt (fun u : ℝ => (u : ℂ) ^ (1 - s)) ((1 - s) * (t : ℂ) ^ (-s)) t := by
    rw [uIcc_of_le hx] at ht
    by_cases hz : 1 - s = 0
    · simpa only [hz, Complex.cpow_zero, zero_mul] using
        (hasDerivAt_const t (1 : ℂ))
    · simpa only [show (1 - s) - 1 = -s by ring] using
        hasDerivAt_ofReal_cpow_const (zero_lt_one.trans_le ht.1).ne' hz
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuousOn_const.mul hc).intervalIntegrable)
  rw [intervalIntegral.integral_const_mul, Complex.ofReal_one, Complex.one_cpow] at h
  have he : -s + 1 = 1 - s := by ring
  have hx' : 0 < x := zero_lt_one.trans_le hx
  simpa only [← he, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx'.ne'),
    Complex.cpow_one] using h

/-- Center the finite Abel identity at the exact pole term used in the approximant. -/
theorem correctedPrimeSum_eq_finiteMellin {q : ℕ} (χ : DirichletCharacter ℂ q)
    {X : ℕ} (hX : 1 ≤ X) {s : ℂ} (hs : 0 < s.re)
    (hi : IntegrableOn (mellinIntegrand χ s) (Ioc (1 : ℝ) (X : ℝ))) :
    correctedPrimeSum χ X s =
      principalIndicator q + (X : ℂ) ^ (-s) * psiError χ X +
        s * ∫ t in (1 : ℝ)..X, mellinIntegrand χ s t := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hψ : psiSum χ (X : ℝ) = ∑ n ∈ Finset.Icc 0 X, twistCoeff χ n := by
    simp only [psiSum, Nat.floor_natCast]
  have hcent (t : ℝ) : psiSum χ t = psiError χ t + principalIndicator q * (t : ℂ) := by
    simp only [psiError, sub_add_cancel]
  have hfinite := finite_dirichlet_partial_summation (twistCoeff χ) (twistCoeff_zero χ) X hs
  change primeSum χ X s = (X : ℂ)^(-s) * (∑ n ∈ Finset.Icc 0 X, twistCoeff χ n) -
    ∫ t in Ioc (1 : ℝ) X, deriv (fun u : ℝ => (u : ℂ)^(-s)) t * psiSum χ t at hfinite
  have hc : ContinuousOn (fun t : ℝ => (t : ℂ)^(-s)) (Icc 1 (X : ℝ)) := by
    intro t ht
    exact (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr
      (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
  have hI : IntegrableOn (fun t : ℝ => (t : ℂ)^(-s)) (Ioc 1 (X : ℝ)) :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsplit : (∫ t in Ioc (1 : ℝ) X, deriv (fun u : ℝ => (u : ℂ)^(-s)) t * psiSum χ t) =
      (-s) * (∫ t in (1 : ℝ)..X, mellinIntegrand χ s t) +
      ((-s) * principalIndicator q) * (∫ t in (1 : ℝ)..X, (t : ℂ)^(-s)) := by
    rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx,
      ← integral_const_mul, ← integral_const_mul, ← integral_add (hi.const_mul (-s))
        (hI.const_mul ((-s) * principalIndicator q))]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    change deriv (fun u : ℝ => (u : ℂ) ^ (-s)) t * psiSum χ t =
      (-s) * (psiError χ t * (t : ℂ) ^ (-(s + 1))) +
        ((-s) * principalIndicator q) * (t : ℂ) ^ (-s)
    rw [Complex.deriv_ofReal_cpow_const ht0.ne' (neg_ne_zero.mpr (Complex.ne_zero_of_re_pos hs)),
      hcent t]
    rw [show -s - 1 = -(s + 1) by ring, ← shiftPower t ht0 s]
    ring
  rw [hsplit, ← hψ, hcent] at hfinite
  have hcorr : correctedPrimeSum χ X s = primeSum χ X s -
      principalIndicator q * ∫ t in (1 : ℝ)..X, (t : ℂ)^(-s) := by
    by_cases hq : q = 1 <;> simp [correctedPrimeSum, principalIndicator, hq]
  rw [hcorr, hfinite]
  have hmain := mainTermIntegral (X : ℝ) hx s
  simp only [Complex.ofReal_natCast] at hmain ⊢
  linear_combination -(principalIndicator q) * hmain

/-- Exact cutoff error. This identity precedes any prime-counting bound. -/
theorem correctedPrimeSum_sub_fullMellin {q : ℕ} (χ : DirichletCharacter ℂ q)
    {X : ℕ} (hX : 1 ≤ X) {s : ℂ} (hs : 0 < s.re)
    (hi : IntegrableOn (mellinIntegrand χ s) (Ioi (1 : ℝ))) :
    correctedPrimeSum χ X s - fullMellin χ s =
      (X : ℂ)^(-s) * psiError χ X - s * ∫ t in Ioi (X : ℝ), mellinIntegrand χ s t := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  rw [correctedPrimeSum_eq_finiteMellin χ hX hs (hi.mono_set Ioc_subset_Ioi_self),
    fullMellin, ← intervalIntegral.integral_Ioi_sub_Ioi hi hx]
  ring

/-- The full centered transform in an Euler half-plane where the boundary
term vanishes can be identified without analytic continuation. -/
theorem fullMellin_eq_euler {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) (hi : IntegrableOn (mellinIntegrand χ s) (Ioi (1 : ℝ)))
    (hb : Tendsto (fun X : ℕ => (X : ℂ)^(-s) * psiError χ X) atTop (𝓝 0)) :
    fullMellin χ s = -deriv (DirichletCharacter.LFunction χ) s /
      DirichletCharacter.LFunction χ s - (if q = 1 then 1 / (s - 1) else 0) := by
  have hl : Tendsto (fun X : ℕ => ∫ t in (1 : ℝ)..(X : ℝ), mellinIntegrand χ s t)
      atTop (𝓝 (∫ t in Ioi (1 : ℝ), mellinIntegrand χ s t)) :=
    intervalIntegral_tendsto_integral_Ioi _ hi tendsto_natCast_atTop_atTop
  have hsum := ((tendsto_const_nhds (x := principalIndicator q)).add hb).add (hl.const_mul s)
  have hlim : Tendsto (fun X : ℕ => principalIndicator q + (X : ℂ)^(-s) * psiError χ X +
      s * ∫ t in (1 : ℝ)..(X : ℝ), mellinIntegrand χ s t) atTop (𝓝 (fullMellin χ s)) := by
    simpa only [fullMellin, add_zero] using hsum
  refine tendsto_nhds_unique (hlim.congr' ?_) (correctedPrimeSum_tendsto_right χ hs)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with X hX
  exact (correctedPrimeSum_eq_finiteMellin χ hX (zero_lt_one.trans hs)
    (hi.mono_set Ioc_subset_Ioi_self)).symm

end AHVR.PrimeReconstruction
