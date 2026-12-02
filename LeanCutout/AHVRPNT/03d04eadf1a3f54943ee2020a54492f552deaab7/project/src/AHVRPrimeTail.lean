import AHVRPrimeRate

/-! Exact logarithmic moments for the tail of partial summation.
The shift `L` lets the bound use `log q + log t` for a fixed conductor. -/

noncomputable section

open Filter Topology MeasureTheory Set

namespace AHVR.PrimeReconstruction

def logSquareTail (L a X : ℝ) : ℝ :=
  X ^ (-a) * ((L + Real.log X) ^ 2 / a +
    2 * (L + Real.log X) / a ^ 2 + 2 / a ^ 3)

theorem logPow_rpowNeg_tendsto {a : ℝ} (ha : 0 < a) (k : ℕ) : Tendsto
    (fun x : ℝ => (Real.log x) ^ k * x ^ (-a)) atTop (𝓝 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) a ha).comp
    Real.tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, Real.rpow_natCast, Real.rpow_def_of_pos hx,
    mul_comm (Real.log x) (-a)]

private theorem logSquareTail_tendsto (L : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (logSquareTail L a) atTop (𝓝 0) := by
  have h := logPow_rpowNeg_tendsto ha
  have hsum : Tendsto (fun x : ℝ =>
      ((Real.log x) ^ 2 * x ^ (-a)) * (1 / a) +
      ((Real.log x) ^ 1 * x ^ (-a)) * (2 * L / a + 2 / a ^ 2) +
      ((Real.log x) ^ 0 * x ^ (-a)) * (L ^ 2 / a + 2 * L / a ^ 2 + 2 / a ^ 3))
      atTop (𝓝 0) := by
    simpa only [zero_mul, zero_add] using
      ((((h 2).mul_const (1 / a)).add ((h 1).mul_const (2 * L / a + 2 / a ^ 2))).add
        ((h 0).mul_const (L ^ 2 / a + 2 * L / a ^ 2 + 2 / a ^ 3)))
  exact hsum.congr (fun x => by dsimp [logSquareTail]; ring)

private theorem neg_logSquareTail_hasDerivAt (L : ℝ) {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (fun t => -logSquareTail L a t)
      ((L + Real.log x) ^ 2 * x ^ (-a - 1)) x := by
  have hL := (Real.hasDerivAt_log hx.ne').const_add L
  have hP := (((hL.pow 2).div_const a).add ((hL.const_mul 2).div_const (a ^ 2))).add_const
    (2 / a ^ 3)
  have hD := ((Real.hasDerivAt_rpow_const (p := -a) (Or.inl hx.ne')).mul hP).neg
  have hTail : HasDerivAt (fun t => -logSquareTail L a t) _ x := hD
  have hpow : x ^ (-a - 1) = x ^ (-a) / x := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  apply hTail.congr_deriv
  simp only [Pi.pow_apply, Pi.add_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one, hpow]
  field_simp [ha.ne', hx.ne'] <;> ring

/-- The exact majorant, including integrability, for all positive abscissa
offsets and lower integration limits. -/
theorem logSquareTail_integral (L : ℝ) {X a : ℝ} (hX : 0 < X) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => (L + Real.log t) ^ 2 * t ^ (-a - 1)) (Ioi X) ∧
      (∫ t in Ioi X, (L + Real.log t) ^ 2 * t ^ (-a - 1)) = logSquareTail L a X := by
  have hd (x : ℝ) (hx : x ∈ Ici X) :=
    neg_logSquareTail_hasDerivAt L ha (hX.trans_le hx)
  have hpos (x : ℝ) (hx : x ∈ Ioi X) : 0 ≤ (L + Real.log x) ^ 2 * x ^ (-a - 1) :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hX.trans hx).le _)
  have hlim : Tendsto (fun t => -logSquareTail L a t) atTop (𝓝 0) := by
    simpa only [neg_zero] using (logSquareTail_tendsto L ha).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim, ?_⟩
  simpa only [zero_sub, neg_neg] using integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim

/-- A square-root times log-squared bound on the character prime-counting
error gives the quantitative centred Mellin-tail bound on Re(s) > 1/2. -/
theorem mellin_tail_le_of_sqrt_logSquared {E : ℝ → ℂ} (L C : ℝ) {s : ℂ}
    {X : ℝ} (hX : 0 < X) (hs : (1 / 2 : ℝ) < s.re)
    (hE : ∀ t ∈ Ioi X, ‖E t‖ ≤ C * (L + Real.log t) ^ 2 * t ^ (1 / 2 : ℝ)) :
    ‖∫ t in Ioi X, E t * (t : ℂ) ^ (-(s + 1))‖ ≤
      C * logSquareTail L (s.re - 1 / 2) X := by
  obtain ⟨hi, hv⟩ := logSquareTail_integral L hX (sub_pos.mpr hs)
  calc
    _ ≤ ∫ t in Ioi X, C * ((L + Real.log t) ^ 2 * t ^ (-(s.re - 1 / 2) - 1)) := by
      apply norm_integral_le_of_norm_le (hi.const_mul C)
      refine (ae_restrict_iff' measurableSet_Ioi).mpr <| .of_forall ?_
      intro t ht
      have ht0 := hX.trans ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      calc
        _ ≤ (C * (L + Real.log t) ^ 2 * t ^ (1 / 2 : ℝ)) * t ^ (-(s + 1)).re :=
          mul_le_mul_of_nonneg_right (hE t ht) (Real.rpow_nonneg ht0.le _)
        _ = C * ((L + Real.log t) ^ 2 * (t ^ (1 / 2 : ℝ) * t ^ (-(s + 1)).re)) := by ring
        _ = _ := by
          rw [← Real.rpow_add ht0, show (1 / 2 : ℝ) + (-(s + 1)).re =
            -(s.re - 1 / 2) - 1 by simp only [Complex.neg_re, Complex.add_re, Complex.one_re]; ring]
    _ = _ := by rw [integral_const_mul, hv]

/-- On the shrinking line the Mellin-tail majorant is at most an explicit
conductor factor times the fifth power of √log X times its exponential decay. -/
theorem eventually_logSquareTail_le_primeTailRate (L : ℝ) (hL : 0 ≤ L) :
    ∀ᶠ X : ℕ in atTop,
      logSquareTail L (Real.sqrt (Real.log (X : ℝ)))⁻¹ X ≤
        (L ^ 2 + 4 * L + 5) * primeTailRate 5 X := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), sqrtLogCutoff_tendsto_atTop.eventually_ge_atTop 1]
    with X hX hroot
  have hx : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  change 1 ≤ Real.sqrt (Real.log (X : ℝ)) at hroot
  unfold logSquareTail primeTailRate
  rw [rpow_neg_inv_sqrt_log_eq hx]
  set u : ℝ := Real.sqrt (Real.log (X : ℝ)) with hu
  have hu2 : u ^ 2 = Real.log (X : ℝ) := Real.sq_sqrt (Real.log_pos hx).le
  rw [← hu2]
  have hpoly : (L + u ^ 2) ^ 2 / u⁻¹ + 2 * (L + u ^ 2) / u⁻¹ ^ 2 + 2 / u⁻¹ ^ 3 =
      L ^ 2 * u ^ 1 + (2 * L) * u ^ 2 + (2 * L + 2) * u ^ 3 + 2 * u ^ 4 + u ^ 5 := by
    simp only [div_eq_mul_inv, ← inv_pow, inv_inv]
    ring
  rw [hpoly]
  have hp (k : ℕ) (hk : k ≤ 5) : u ^ k ≤ u ^ 5 := pow_le_pow_right₀ hroot hk
  calc
    _ ≤ Real.exp (-u) * ((L ^ 2 + 4 * L + 5) * u ^ 5) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      calc
        _ ≤ L ^ 2 * u ^ 5 + (2 * L) * u ^ 5 + (2 * L + 2) * u ^ 5 + 2 * u ^ 5 + u ^ 5 :=
          add_le_add (add_le_add (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left (hp 1 (by decide)) (sq_nonneg L))
            (mul_le_mul_of_nonneg_left (hp 2 (by decide)) (by positivity)))
            (mul_le_mul_of_nonneg_left (hp 3 (by decide)) (by positivity)))
            (mul_le_mul_of_nonneg_left (hp 4 (by decide)) (by norm_num))) le_rfl
        _ = _ := by ring
    _ = _ := by ring

/-- Uniform in the imaginary part for |s| ≤ M. This converts a bound on the
raw summatory error to the arithmetic rate used for the resolvent response. -/
theorem eventually_scaled_mellin_tail_bound {E : ℝ → ℂ} {L C M : ℝ}
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hE : ∀ᶠ X : ℕ in atTop, ∀ t ∈ Ioi (X : ℝ),
      ‖E t‖ ≤ C * (L + Real.log t) ^ 2 * t ^ (1 / 2 : ℝ)) :
    ∀ᶠ X : ℕ in atTop, ∀ s : ℂ,
      s.re = 1 / 2 + (Real.sqrt (Real.log (X : ℝ)))⁻¹ → ‖s‖ ≤ M →
      ‖s * ∫ t in Ioi (X : ℝ), E t * (t : ℂ) ^ (-(s + 1))‖ ≤
        (M * C * (L ^ 2 + 4 * L + 5)) * primeTailRate 5 X := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_logSquareTail_le_primeTailRate L hL,
      hE] with X hX htail herr
  intro s hs hsM
  have hx : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hwidth : 0 < (Real.sqrt (Real.log (X : ℝ)))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (Real.log_pos hx))
  have h := mellin_tail_le_of_sqrt_logSquared (s := s) L C
    (zero_lt_one.trans hx) (by linarith) herr
  rw [show s.re - 1 / 2 = (Real.sqrt (Real.log (X : ℝ)))⁻¹ by linarith] at h
  rw [norm_mul]
  calc
    _ ≤ M * ‖∫ t in Ioi (X : ℝ), E t * (t : ℂ) ^ (-(s + 1))‖ :=
      mul_le_mul_of_nonneg_right hsM (norm_nonneg _)
    _ ≤ M * (C * ((L ^ 2 + 4 * L + 5) * primeTailRate 5 X)) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left htail hC)) hM
    _ = _ := by ring

/-- The other term in Abel summation, evaluated at the finite endpoint. -/
theorem eventually_mellin_endpoint_bound {E : ℝ → ℂ} {L C : ℝ}
    (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hE : ∀ᶠ X : ℕ in atTop, ‖E X‖ ≤
      C * (L + Real.log X) ^ 2 * (X : ℝ) ^ (1 / 2 : ℝ)) :
    ∀ᶠ X : ℕ in atTop, ∀ s : ℂ,
      s.re = 1 / 2 + (Real.sqrt (Real.log (X : ℝ)))⁻¹ →
      ‖(X : ℂ) ^ (-s) * E X‖ ≤ C * (L + 1) ^ 2 * primeTailRate 5 X := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), sqrtLogCutoff_tendsto_atTop.eventually_ge_atTop 1,
      hE] with X hX hroot herr
  intro s hs
  have hx : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hx0 := zero_lt_one.trans hx
  change 1 ≤ Real.sqrt (Real.log (X : ℝ)) at hroot
  have hnorm : ‖(X : ℂ) ^ (-s)‖ = (X : ℝ) ^ (-s).re := by
    simpa only [Complex.ofReal_natCast] using Complex.norm_cpow_eq_rpow_re_of_pos hx0 (-s)
  have hfac : (X : ℝ) ^ (-s).re * (X : ℝ) ^ (1 / 2 : ℝ) =
      Real.exp (-Real.sqrt (Real.log (X : ℝ))) := by
    rw [← Real.rpow_add hx0, Complex.neg_re, hs,
      show -(1 / 2 + (Real.sqrt (Real.log (X : ℝ)))⁻¹) + 1 / 2 =
        -(Real.sqrt (Real.log (X : ℝ)))⁻¹ by ring,
      rpow_neg_inv_sqrt_log_eq hx]
  rw [norm_mul, hnorm]
  calc
    _ ≤ (X : ℝ) ^ (-s).re * (C * (L + Real.log X) ^ 2 * (X : ℝ) ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left herr (Real.rpow_nonneg hx0.le _)
    _ = C * (L + Real.log X) ^ 2 * Real.exp (-Real.sqrt (Real.log (X : ℝ))) := by
      rw [← hfac]
      ring
    _ ≤ _ := by
      unfold primeTailRate
      set u : ℝ := Real.sqrt (Real.log (X : ℝ)) with hu
      have hu2 : u ^ 2 = Real.log (X : ℝ) := Real.sq_sqrt (Real.log_pos hx).le
      rw [← hu2, ← mul_assoc (C * _) (u ^ 5)]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC
      have hp (k : ℕ) (hk : k ≤ 5) : u ^ k ≤ u ^ 5 := pow_le_pow_right₀ hroot hk
      have h0 : 1 ≤ u ^ 5 := by simpa only [pow_zero] using hp 0 (by decide)
      calc
        (L + u ^ 2) ^ 2 = L ^ 2 * 1 + (2 * L) * u ^ 2 + u ^ 4 := by ring
        _ ≤ L ^ 2 * u ^ 5 + (2 * L) * u ^ 5 + u ^ 5 :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 (sq_nonneg L))
            (mul_le_mul_of_nonneg_left (hp 2 (by decide)) (by positivity))) (hp 4 (by decide))
        _ = _ := by ring

end AHVR.PrimeReconstruction
