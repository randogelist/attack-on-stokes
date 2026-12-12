import KTheta6N.Spine.KTArchIntegral
import KTheta6N.Spine.KTArchEnergy
import KTheta6N.Spine.KTArchScale

section CompactMajorants

open Filter Topology Set MeasureTheory Finset

namespace KTheta.Stage3.Arch

noncomputable def envelope (n : ℕ) (y : ℝ) : ℝ :=
  (1 + 2 * Real.pi * y)^5 * Real.exp (-(1 / (8*(n:ℝ)) * y))

lemma envelope_integrable (n : ℕ) (hn : 0 < n) : Integrable (envelope n) μpos := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hr : 0 < 1 / (8*(n:ℝ)) := by positivity
  have hg : IntegrableOn (fun y : ℝ =>
      (2*Real.pi)^5 * 32 * (y^0 * Real.exp (-(1 / (8*(n:ℝ)) * y))) +
      (2*Real.pi)^5 * 32 * (y^5 * Real.exp (-(1 / (8*(n:ℝ)) * y)))) (Ioi 0) :=
    ((Apery.integrableOn_pow_mul_exp_neg_mul 0 hr).const_mul _).add
      ((Apery.integrableOn_pow_mul_exp_neg_mul 5 hr).const_mul _)
  have hcont : Continuous (envelope n) := by unfold envelope; fun_prop
  refine hg.mono' hcont.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr
    (Filter.Eventually.of_forall fun y hy => ?_)
  have hy : 0 < y := hy
  rw [Real.norm_of_nonneg (by unfold envelope; positivity)]
  unfold envelope
  have h1 : (1 + 2*Real.pi*y)^5 ≤ (2*Real.pi)^5 * (1+y)^5 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [Real.pi_gt_three]) 5
  have h2 : (1+y)^5 ≤ 32*(1+y^5) := by
    rcases le_or_gt y 1 with h | h
    · have hp : (1+y)^5 ≤ 2^5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
      have hnn : 0 ≤ y^5 := by positivity
      nlinarith
    · have hp : (1+y)^5 ≤ (2*y)^5 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 5
      have hnn : 0 ≤ y^5 := by positivity
      nlinarith
  calc (1+2*Real.pi*y)^5 * Real.exp (-(1 / (8*(n:ℝ)) * y))
      ≤ (2*Real.pi)^5 * (32*(1+y^5)) *
          Real.exp (-(1 / (8*(n:ℝ)) * y)) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = _ := by simp only [pow_zero, one_mul]; ring

lemma envelope_integral_le (n : ℕ) (hn : 0 < n) :
    ∫ y, envelope n y ∂μpos ≤ (2*Real.pi)^5 * 32 * 121 * (8*(n:ℝ))^6 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact integral_one_add_pow_mul_exp (by linarith : (1:ℝ) ≤ 8*(n:ℝ))

lemma log_envelope_constant_le : Real.log ((2*Real.pi)^5 * 32 * 121) ≤ 18 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have he : (2.7182818283:ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h18 : Real.exp 18 = Real.exp 1 ^ 18 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h18]
  have hpow : (2.7182818283:ℝ)^18 ≤ Real.exp 1^18 :=
    pow_le_pow_left₀ (by norm_num) he.le 18
  have h2pi : (2*Real.pi)^5 ≤ (6.3:ℝ)^5 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 5
  calc (2*Real.pi)^5 * 32 * 121 ≤ (6.3:ℝ)^5 * 32 * 121 := by gcongr
    _ ≤ (2.7182818283:ℝ)^18 := by norm_num
    _ ≤ Real.exp 1^18 := hpow

/-- The pointwise configuration estimate is sufficient: all multiple
integration, factorial and logarithm operations are proved here. -/
theorem log_rawValue_le_of_configuration (n : ℕ) (hn : 0 < n) (A : ℝ)
    (hconfig : ∀ y : Fin (6*n) → ℝ, (∀ i, 0 < y i) → Function.Injective y →
      configuration n y ≤ Real.exp A * ∏ i, envelope n (y i)) :
    Real.log (KTheta.rawValue n) ≤ Real.log (Family.scale n : ℝ) + A +
      36*(n:ℝ)*Real.log (8*(n:ℝ)) + 108*(n:ℝ) := by
  let I : ℝ := ∫ y : Fin (6*n) → ℝ, configuration n y
    ∂(Measure.pi fun _ : Fin (6*n) => μpos)
  have hS : (0:ℝ) < Family.scale n := by exact_mod_cast Family.scale_pos n
  have hf : (0:ℝ) < ((6*n).factorial : ℝ) := by positivity
  have hraw : KTheta.rawValue n = (Family.scale n : ℝ) *
      ((1 / ((6*n).factorial : ℝ)) * I) := rawValue_eq_integral n
  have hI : 0 < I := by
    have hp := KTheta.Positive.rawValue_pos n
    rw [hraw] at hp
    by_contra hi
    have hi0 : I ≤ 0 := le_of_not_gt hi
    have hm : (Family.scale n : ℝ) * ((1 / ((6*n).factorial : ℝ)) * I) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hS.le
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hi0)
    exact (not_le_of_gt hp) hm
  have hg0 : 0 ≤ ∫ y, envelope n y ∂μpos := by
    refine setIntegral_nonneg measurableSet_Ioi fun y hy => ?_
    have hy : 0 < y := hy
    unfold envelope
    positivity
  have hbound : I ≤ Real.exp A * (∫ y, envelope n y ∂μpos)^(6*n) := by
    calc I ≤ ∫ y : Fin (6*n) → ℝ, Real.exp A * ∏ i, envelope n (y i)
          ∂(Measure.pi fun _ : Fin (6*n) => μpos) := by
          refine integral_mono_of_nonneg ?_
            ((Integrable.fintype_prod fun _ : Fin (6*n) => envelope_integrable n hn).const_mul _) ?_
          · filter_upwards [ae_pos_injective (6*n)] with y hy
            exact mul_nonneg (sq_nonneg _)
              (Finset.prod_pos fun j _ => KTheta.Positive.density_pos n (hy.1 j)).le
          · filter_upwards [ae_pos_injective (6*n)] with y hy
            exact hconfig y hy.1 hy.2
      _ = Real.exp A * (∫ y, envelope n y ∂μpos)^(6*n) := by
          rw [integral_const_mul,
            integral_fintype_prod_eq_prod (fun _ : Fin (6*n) => envelope n),
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hC : (0:ℝ) < (2*Real.pi)^5 * 32 * 121 := by positivity
  have hlogI : Real.log I ≤ A +
      (6*(n:ℝ)) * (Real.log ((2*Real.pi)^5*32*121) + 6*Real.log (8*(n:ℝ))) := by
    calc Real.log I ≤
        Real.log (Real.exp A * ((2*Real.pi)^5*32*121*(8*(n:ℝ))^6)^(6*n)) := by
          refine Real.log_le_log hI (hbound.trans ?_)
          gcongr
          exact envelope_integral_le n hn
      _ = _ := by
        rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
          Real.log_pow, Real.log_mul hC.ne' (by positivity), Real.log_pow]
        push_cast
        ring
  have hfaclog : Real.log (1 / ((6*n).factorial : ℝ)) ≤ 0 := by
    rw [one_div, Real.log_inv]
    have hf1 : (1:ℝ) ≤ ((6*n).factorial : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero (6*n)))
    have h := Real.log_nonneg hf1
    linarith
  rw [hraw, Real.log_mul hS.ne' (by positivity),
    Real.log_mul (by positivity) hI.ne']
  have hc := mul_le_mul_of_nonneg_left log_envelope_constant_le
    (by positivity : (0:ℝ) ≤ 6*(n:ℝ))
  linarith

/-- The exact quadratic-logarithmic cancellation after the actual
compact scale is inserted.  The only premise is a pointwise integrand
majorant, not a hypothesis about `rawValue` or its asymptotic rate. -/
theorem log_rawValue_energy_bound (n : ℕ) (hn : 0 < n) (E C D : ℝ)
    (hconfig : ∀ y : Fin (6*n) → ℝ, (∀ i, 0 < y i) → Function.Injective y →
      configuration n y ≤
        Real.exp (36*(n:ℝ)^2*Real.log (8*(n:ℝ)) + 64*E*(n:ℝ)^2 +
          C*(n:ℝ)*Real.log (8*(n:ℝ)) + D*(n:ℝ)) *
          ∏ i, envelope n (y i)) :
    Real.log (KTheta.rawValue n) ≤
      64*(scaleConstant+E)*(n:ℝ)^2 +
        (C+66)*(n:ℝ)*Real.log (8*(n:ℝ)) + (D+144)*(n:ℝ) := by
  have h1 := log_rawValue_le_of_configuration n hn _ hconfig
  have h2 := log_scale_le n hn
  linarith

/-- All fixed linear and `n log n` errors are negligible at the
quadratic scale. This has no semantic compact-family hypothesis. -/
theorem eventually_log_error (C D ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      C*(n:ℝ)*Real.log (8*(n:ℝ)) + D*(n:ℝ) ≤ ε*(n:ℝ)^2 := by
  let c : ℝ := |C|+1
  let d : ℝ := |D|+1
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : C ≤ c := by dsimp [c]; linarith [le_abs_self C]
  have hD : D ≤ d := by dsimp [d]; linarith [le_abs_self D]
  have hK : Tendsto (fun n : ℕ => 8*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 8)
  have hlog : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ ε/(32*c)*‖x‖ :=
    Real.isLittleO_log_id_atTop.def (by positivity)
  have hlin : ∀ᶠ n : ℕ in atTop, d < ε/4*(n:ℝ) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by positivity : (0:ℝ) < ε/4)).eventually_gt_atTop d
  filter_upwards [hK.eventually hlog, hlin, eventually_ge_atTop (1:ℕ)] with n hl hd hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hK0 : 0 < 8*(n:ℝ) := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hK0] at hl
  have hlog' : Real.log (8*(n:ℝ)) ≤ ε/(32*c)*(8*(n:ℝ)) :=
    (le_abs_self _).trans hl
  have hlog0 : 0 ≤ Real.log (8*(n:ℝ)) := Real.log_nonneg (by linarith)
  have hterm1 : C*(n:ℝ)*Real.log (8*(n:ℝ)) ≤ ε/4*(n:ℝ)^2 := by
    calc C*(n:ℝ)*Real.log (8*(n:ℝ)) ≤ c*(n:ℝ)*Real.log (8*(n:ℝ)) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC hn0) hlog0
      _ ≤ c*(n:ℝ)*(ε/(32*c)*(8*(n:ℝ))) :=
          mul_le_mul_of_nonneg_left hlog' (mul_nonneg hc.le hn0)
      _ = _ := by field_simp [hc.ne']; ring
  have hterm2 : D*(n:ℝ) ≤ ε/4*(n:ℝ)^2 := by
    calc D*(n:ℝ) ≤ d*(n:ℝ) := mul_le_mul_of_nonneg_right hD hn0
      _ ≤ (ε/4*(n:ℝ))*(n:ℝ) := mul_le_mul_of_nonneg_right hd.le hn0
      _ = _ := by ring
  nlinarith [sq_nonneg (n:ℝ)]

/-- Explicit remaining boundary of this candidate: a compact
configuration bound and a REAL energy cap imply the audited arch field.
Neither premise is supplied by a Boolean checker in this file. -/
theorem arch_of_configuration_bound (E C D : ℝ)
    (hcap : scaleConstant + E ≤ -(61/100:ℝ))
    (hconfig : ∀ n : ℕ, 0 < n → ∀ y : Fin (6*n) → ℝ,
      (∀ i, 0 < y i) → Function.Injective y →
      configuration n y ≤
        Real.exp (36*(n:ℝ)^2*Real.log (8*(n:ℝ)) + 64*E*(n:ℝ)^2 +
          C*(n:ℝ)*Real.log (8*(n:ℝ)) + D*(n:ℝ)) *
          ∏ i, envelope n (y i)) :
    KTheta.RateUpper (fun n => Real.log (KTheta.rawValue n)) (-(976/25:ℝ)) := by
  intro ε hε
  filter_upwards [eventually_log_error (C+66) (D+144) ε hε,
    eventually_gt_atTop (0:ℕ)] with n he hn
  have hbound := log_rawValue_energy_bound n hn E C D (hconfig n hn)
  have hscaled := mul_le_mul_of_nonneg_right hcap (sq_nonneg (n:ℝ))
  nlinarith

end KTheta.Stage3.Arch

end CompactMajorants
