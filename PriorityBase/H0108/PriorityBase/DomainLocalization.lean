import PriorityBase.LocalizationPotential
import PriorityBase.NewtonianPressure
import PriorityBase.PeriodicWindowGluing
import PriorityBase.PeriodizedData

/-! Local observations comparing one periodic datum with genuine compactly
supported Euclidean data at arbitrarily large radii. -/
namespace PriorityBase.DomainLocalization
open ModifiedNSE Metric Set Filter
open LocalizationPotential PressureLocalization
open scoped Topology
noncomputable section

/-- All spatial derivatives of the lifted datum survive localization on the
strict interior. In particular this covers the transport and viscous terms. -/
theorem localized_derivatives {d : ℕ} (a : Physical.Field d) (ha : Periodic.Admissible a)
    {R : ℝ} (hR : 0 < R) {x : Euclidean.Space d} (hx : ‖x‖ < 2 * R) (m : ℕ) :
    iteratedFDeriv ℝ m (localized a ha R hR).value x =
      iteratedFDeriv ℝ m (fun y => a (Periodic.quotientPoint y)) x := by
  have inside : x ∈ ball 0 (2*R) := by simpa using hx
  have near : ((localized a ha R hR).value : Euclidean.Field d) =ᶠ[𝓝 x]
      (fun y => a (Periodic.quotientPoint y)) := by
    filter_upwards [isOpen_ball.mem_nhds inside] with y hy
    exact localized_eq a ha hR (ball_subset_closedBall hy)
  exact (near.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds

/-- The selected H0108 whole-space Schwartz data give a componentwise
pressure-gradient stress integral tending to zero uniformly on growing balls.
The constant depends only on the datum and dimension. -/
theorem localized_stressGradientGap {n : ℕ} (a : Physical.Field (n+1)) (ha : Periodic.Admissible a) :
    ∃ C ≥ (0 : ℝ), ∀ R (hR : 1 ≤ R) (k : Fin (n+1)) (x : Euclidean.Space (n+1)),
      ‖x‖ ≤ R → |stressGradientGap (localized a ha R (zero_lt_one.trans_le hR)).value
        (fun y => a (Periodic.quotientPoint y)) k x| ≤ C / R := by
  obtain ⟨B,hB,periodic,whole⟩ := uniform_localization_bound a ha
  refine ⟨((n+1 : ℝ)^3*(n+6))*(B^2+B^2), by positivity, ?_⟩
  intro R hR k x hx
  have hp := zero_lt_one.trans_le hR
  apply stressGradientGap_le (localized a ha R hp).value.continuous ha.1.continuous hp _ _ _ k hx
  · intro y i
    exact (PiLp.norm_apply_le _ i).trans (whole R hR y)
  · intro y i
    exact (PiLp.norm_apply_le _ i).trans (periodic _)
  · intro y hy
    exact localized_eq a ha hp (by simpa using hy)


open MeasureTheory
open scoped ENNReal

/-- The initial kinetic energy of the chosen Schwartz data grows at most
like the volume of the localization ball, with a radius-independent constant. -/
theorem localized_energy {d : ℕ} (a : Physical.Field d) (ha : Periodic.Admissible a) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ R (hR : 1 ≤ R),
      (∫⁻ x, ENNReal.ofReal (‖(localized a ha R (zero_lt_one.trans_le hR)).value x‖^2)) ≤
        C * ENNReal.ofReal (R^d) := by
  obtain ⟨B,hB,_,bound⟩ := uniform_localization_bound a ha
  let ball₄ := closedBall (0 : Euclidean.Space d) 4
  refine ⟨ENNReal.ofReal (B^2) * volume ball₄,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall _ _).measure_lt_top, ?_⟩
  intro R hR
  let f := (localized a ha R (zero_lt_one.trans_le hR)).value
  let big := closedBall (0 : Euclidean.Space d) (4*R)
  have maj (x : Euclidean.Space d) : ENNReal.ofReal (‖f x‖^2) ≤
      big.indicator (fun _ => ENNReal.ofReal (B^2)) x := by
    by_cases h : x ∈ big
    · rw [indicator_of_mem h]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (bound R hR x) _)
    · rw [indicator_of_notMem h]
      simp only [f, localized_zero a ha (zero_lt_one.trans_le hR) h, norm_zero, zero_pow (by decide : 2 ≠ 0),
        ENNReal.ofReal_zero, le_refl]
  calc
    _ ≤ _ := lintegral_mono maj
    _ = ENNReal.ofReal (B^2) * volume big := by rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
    _ = _ := by
      dsimp only [big, ball₄]
      rw [mul_comm (4:ℝ) R, Measure.addHaar_closedBall_mul_of_pos volume _ (zero_lt_one.trans_le hR)]
      simp [mul_comm, mul_left_comm]

/-- A classical native Euclidean solution through H, issued from the
specific localization rather than an arbitrary comparison datum. -/
structure LocalizedFlow {d : ℕ} (ν : ℝ) (a : Physical.Field d)
    (ha : Periodic.Admissible a) (H : ℝ) where
  radius : ℝ
  large : 1 ≤ radius
  velocity : Euclidean.Velocity d
  pressure : Euclidean.Pressure d
  life : ℝ≥0∞
  past : ENNReal.ofReal H < life
  solves : Euclidean.Evolution ν (localized a ha radius (zero_lt_one.trans_le large)) velocity pressure life

/-- Uniform localizer bounds pass to the periodic trajectory by preterminal
pointwise convergence. The comparison only uses times strictly before the
periodic front's lifetime, even when the Euclidean window reaches it. -/
theorem regular_of_localized_flows {d : ℕ} {ν : ℝ} {a : Physical.Field d}
    (ha : Periodic.Admissible a) {u : Physical.Velocity d} {p : Periodic.Pressure d}
    {τ : ℝ≥0∞} (f : Periodic.MaximalFront ν a u p τ)
    (terminal : τ < ⊤ → (∫⁻ t in Ico 0 τ.toReal, Physical.serrinDensity (u t)) = ⊤)
    (windows : ∀ H > (0 : ℝ), ∃ (M : ℝ) (g : ℕ → LocalizedFlow ν a ha H),
      (∀ n : ℕ, (n : ℝ) ≤ (g n).radius) ∧
      (∀ n t, t ∈ Icc 0 H → ∀ x : Euclidean.Space d,
        ‖x‖ ≤ (g n).radius → ‖(g n).velocity t x‖ ≤ M) ∧
      ∀ t ∈ Icc (0:ℝ) H, ENNReal.ofReal t < τ → ∀ x,
        Tendsto (fun n => (g n).velocity t x) atTop (𝓝 (u t (Periodic.quotientPoint x)))) :
    Periodic.Regular ν a := by
  apply (Periodic.regular_iff_lifetime_top f).mpr
  by_contra hτ
  obtain ⟨M, g, grow, bound, conv⟩ := windows τ.toReal (ENNReal.toReal_pos f.positive.ne' hτ)
  have density (t : ℝ) (ht : t ∈ Ico 0 τ.toReal) : Physical.serrinDensity (u t) ≤ ENNReal.ofReal M ^ 4 := by
    apply PeriodicWindowGluing.serrinDensity_le_of_bound
    intro y
    choose z hz using fun i => QuotientAddGroup.mk_surjective (y i)
    let x : Euclidean.Space d := WithLp.toLp 2 z
    have lifts : Periodic.quotientPoint x = y := funext hz
    have hit : ENNReal.ofReal t < τ := by
      conv_rhs => rw [← ENNReal.ofReal_toReal hτ]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos f.positive.ne' hτ)).mpr ht.2
    rw [← lifts]
    apply le_of_tendsto (conv t ⟨ht.1,ht.2.le⟩ hit x).norm
    obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    exact bound n t ⟨ht.1,ht.2.le⟩ x ((hN.trans (by exact_mod_cast hn)).trans (grow n))
  have h := setLIntegral_mono (μ := volume) measurable_const density
  rw [terminal (lt_top_iff_ne_top.mpr hτ), setLIntegral_const] at h
  exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) measure_Ico_lt_top).not_ge h

end
end PriorityBase.DomainLocalization
