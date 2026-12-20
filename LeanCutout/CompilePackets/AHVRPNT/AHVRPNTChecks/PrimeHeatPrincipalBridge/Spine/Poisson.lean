import AHVRPNTChecks.PrimeHeatPrincipalBridge.Spine.Disk

/-! Principal specialization of the occurrence expansion in AHVRPrincipal
and AHVRAssembly. Realness comes from the explicit input hRH. -/

namespace AHVR.PrimeReconstruction.HeatLink
open OverflowResidueRH

private theorem occurrence_real (hRH : RiemannHypothesis) (i : EntireXiPullbackZeroOccurrence) :
    (entireXiPullbackZeroOccurrenceLoc i).im = 0 :=
  riemannHypothesis_iff_entireXiPullback_zeros_real.mp hRH
    _ (entireXiPullbackZeroOccurrenceLoc_is_zero i)

/-- The positive-width Poisson series over all noncentral zero occurrences of
xi converges to its logarithmic derivative with the central term removed. -/
theorem positive_occurrences (hRH : RiemannHypothesis) (τ a : ℝ) (ha : 0 < a) :
    HasSum (fun i : EntireXiPullbackZeroOccurrence =>
      a / ((τ - (entireXiPullbackZeroOccurrenceLoc i).re) ^ 2 + a ^ 2))
      ((logDerivativeResponse entireRiemannXi (chart a τ)).re -
        (entireXiPullbackOriginMultiplicity : ℝ) * a / (τ ^ 2 + a ^ 2)) := by
  let z : ℂ := ⟨τ, -a⟩
  have hzre : z.re = τ := rfl
  have hzim : z.im = -a := rfl
  have hz0 : z ≠ 0 := fun h => (neg_ne_zero.mpr ha.ne') (congrArg Complex.im h)
  have hzloc (i : EntireXiPullbackZeroOccurrence) :
      z ≠ entireXiPullbackZeroOccurrenceLoc i := by
    intro h
    have he := congrArg Complex.im h
    rw [hzim, occurrence_real hRH] at he
    exact (neg_ne_zero.mpr ha.ne') he
  have hshift : (1 / 2 : ℂ) + Complex.I * z = chart a τ := by
    apply Complex.ext
    · rw [critical_shift_re, hzim]
      change 1 / 2 - -a = 1 / 2 + a
      ring
    · rw [Complex.add_im, Complex.I_mul_im, hzre]
      change ((1 / 2 : ℂ).im + τ) = τ
      norm_num
  have hresponse : (logDerivativeResponse EntireXiPullback z).im =
      (logDerivativeResponse entireRiemannXi (chart a τ)).re := by
    rw [EntireXiPullback_logDeriv_chain_rule, Complex.I_mul_im, hshift] <;> rfl
  have horigin : ((entireXiPullbackOriginMultiplicity : ℂ) / z).im =
      (entireXiPullbackOriginMultiplicity : ℝ) * a / (τ ^ 2 + a ^ 2) := by
    simp only [Complex.div_im, Complex.natCast_im, Complex.natCast_re,
      Complex.normSq_apply, hzre, hzim, zero_mul, zero_div, zero_sub,
      neg_mul_neg, mul_neg, neg_mul, neg_div, neg_neg, sq]
  have hexp := congrArg Complex.im
    (entireXiPullback_logDerivative_canonicalExpansion_unconditional z hz0 hzloc)
  rw [hresponse, Complex.add_im, horigin] at hexp
  have hseries :
      (hadamardRegularizedLogDerivSeries entireXiPullbackZeroOccurrenceLoc z).im =
      (logDerivativeResponse entireRiemannXi (chart a τ)).re -
        (entireXiPullbackOriginMultiplicity : ℝ) * a / (τ ^ 2 + a ^ 2) := by
    linarith only [hexp]
  rw [← hseries]
  have H := entireXiPullbackThetaDyadicBoundaryGrowthData.toHadamardZeroInvSqSummability
  apply (Complex.hasSum_im (H.summable_regularized hzloc).hasSum).congr_fun
  intro i
  simp only [Complex.add_im, one_div, Complex.inv_im, Complex.normSq_apply,
    Complex.sub_im, Complex.sub_re, hzre, hzim, occurrence_real hRH,
    sub_zero, neg_zero, zero_div, add_zero, neg_neg, neg_mul_neg, sq]

/-- The full occurrence divisor gives the real logarithmic derivative of xi
at every positive distance from the critical line. -/
theorem all_occurrences (hRH : RiemannHypothesis) (τ a : ℝ) (ha : 0 < a) :
    HasSum (fun i => a / ((τ - xiOrdinate i) ^ 2 + a ^ 2))
      (logDerivativeResponse entireRiemannXi (chart a τ)).re := by
  let c := (entireXiPullbackOriginMultiplicity : ℝ) * a / (τ ^ 2 + a ^ 2)
  let d := (logDerivativeResponse entireRiemannXi (chart a τ)).re
  have hsum : HasSum (fun i => a / ((τ - xiOrdinate i) ^ 2 + a ^ 2))
      (c + (d - c)) := by
    apply HasSum.sum
    · change HasSum (fun _ : Fin entireXiPullbackOriginMultiplicity =>
        a / ((τ - 0) ^ 2 + a ^ 2)) c
      let m := entireXiPullbackOriginMultiplicity
      let w := a / (τ ^ 2 + a ^ 2)
      have htotal : (∑ _ : Fin m, w) = c := calc
        (∑ _ : Fin m, w) = m • w := Fin.sum_const m w
        _ = (m : ℝ) * w := nsmul_eq_mul m w
        _ = c := (mul_div_assoc (m : ℝ) a (τ ^ 2 + a ^ 2)).symm
      rw [sub_zero, ← htotal]
      exact hasSum_fintype (fun _ : Fin m => w)
    · exact positive_occurrences hRH τ a ha
  rwa [show c + (d - c) = d by ring] at hsum

theorem principal_poisson_of_rh (hRH : RiemannHypothesis) :
    PoissonIdentity (1 : DirichletCharacter ℂ 1) xiOrdinate := by
  classical
  intro τ a ha
  have eqXi : Character.completion (1 : DirichletCharacter ℂ 1) =
      OverflowResidueRH.entireRiemannXi := by
    funext z
    simp [Character.completion]
  simpa only [characterResponse, eqXi, OverflowResidueRH.logDerivativeResponse] using
    all_occurrences hRH τ a ha

end AHVR.PrimeReconstruction.HeatLink
