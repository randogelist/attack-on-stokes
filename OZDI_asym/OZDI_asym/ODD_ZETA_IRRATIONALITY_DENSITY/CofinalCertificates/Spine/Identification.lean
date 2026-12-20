import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Completion
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! # Identification of the completed coefficient vector on the real radius -/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

open Filter
open scoped Topology

private theorem geometric_energy {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => ‖star (z ^ n)‖ ^ 2) := by
  have hr : ‖z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hz (by decide)
  have hs := (hasSum_geometric_of_lt_one (sq_nonneg ‖z‖) hr).summable
  refine hs.congr fun n => ?_
  rw [norm_star, norm_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]

private def evalVector (z : ℂ) (hz : ‖z‖ < 1) : CoeffSpace :=
  ofSequence (fun n => star (z ^ n)) (geometric_energy hz)

private theorem vector_series (v : CoeffSpace) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => v n * z ^ n) (inner ℂ (evalVector z hz) v) := by
  have he (x y : ℂ) : inner ℂ x y = star x * y := RCLike.inner_apply' x y
  simpa only [he, evalVector, ofSequence_apply, star_star, mul_comm] using
    (lp.hasSum_inner (𝕜 := ℂ) (evalVector z hz) v)

private def vectorProfile (v : CoeffSpace) (z : ℂ) : ℂ :=
  1 - z * (∑' n : ℕ, v n * z ^ n)

private theorem vectorProfile_limit {u : ℕ → CoeffSpace} {v : CoeffSpace}
    (h : Tendsto u atTop (𝓝 v)) {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun i => vectorProfile (u i) z) atTop (𝓝 (vectorProfile v z)) := by
  have hi : Tendsto (fun i => inner ℂ (evalVector z hz) (u i))
      atTop (𝓝 (inner ℂ (evalVector z hz) v)) :=
    tendsto_const_nhds.inner (𝕜 := ℂ) h
  have he (w : CoeffSpace) : vectorProfile w z = 1 - z * inner ℂ (evalVector z hz) w := by
    rw [vectorProfile, (vector_series w hz).tsum_eq]
  simp_rw [he]
  exact tendsto_const_nhds.sub (hi.const_mul z)

private def vectorCoeff (v : CoeffSpace) (n : ℕ) : ℂ :=
  (if n = 0 then 1 else 0) - shiftCoeff (fun k => v k) 1 n

private theorem vectorProfile_hasSum (v : CoeffSpace) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => vectorCoeff v n * z ^ n) (vectorProfile v z) := by
  have hone : HasSum (fun n : ℕ => (if n = 0 then (1 : ℂ) else 0) * z ^ n) 1 := by
    apply (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun
    intro n
    by_cases hn : n = 0 <;> simp [hn]
  have h := vector_series v hz
  have hs := shift_hasSum h 1
  rw [pow_one] at hs
  rw [vectorProfile, h.tsum_eq]
  unfold vectorCoeff
  exact (hone.sub hs).congr_fun (fun _ => sub_mul _ _ _)

private theorem analytic_of_coefficients {c : ℕ → ℂ} {f : ℂ → ℂ}
    (hs : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => c n * z ^ n) (f z)) :
    AnalyticAt ℂ f 0 := by
  refine ⟨FormalMultilinearSeries.ofScalars ℂ c, hasFPowerSeriesAt_iff'.mpr ?_⟩
  filter_upwards [hs] with z hz
  simp only [sub_zero, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
  exact hz.congr_fun (fun n => mul_comm (z ^ n) (c n))

private theorem frequently_eq_of_real_radius {f g : ℂ → ℂ}
    (h : ∀ r : ℝ, 0 < r → r < 1 → f (r : ℂ) = g (r : ℂ)) :
    ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z := by
  intro hn
  change {z : ℂ | f z ≠ g z} ∈ 𝓝[≠] (0 : ℂ) at hn
  obtain ⟨δ, hδ, ht⟩ := Metric.mem_nhdsWithin_iff.mp hn
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hδ zero_lt_one)
  have hb : (r : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact (lt_min_iff.mp hr').1
  have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  exact ht ⟨hb, hne⟩ (h r hr (lt_min_iff.mp hr').2)

private theorem vector_identification (v : CoeffSpace)
    (h : ∀ r : ℝ, 0 < r → r < 1 → vectorProfile v (r : ℂ) = diskProfile (r : ℂ))
    (n : ℕ) : v n = -baseCoeff (n + 1) := by
  have hball : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hv : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun k => vectorCoeff v k * z ^ k)
      (vectorProfile v z) := hball.mono (fun _ hz => vectorProfile_hasSum v hz)
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun k => baseCoeff k * z ^ k)
      (diskProfile z) := hball.mono (fun _ hz => base_hasSum hz)
  have he := ((analytic_of_coefficients hv).frequently_eq_iff_eventually_eq
    (analytic_of_coefficients hb)).mp (frequently_eq_of_real_radius h)
  have hc : vectorCoeff v = baseCoeff := by
    refine coeff_unique_germ (f := diskProfile) ?_ hb
    filter_upwards [hv, he] with z hs hz
    rw [← hz]
    exact hs
  have hn : -v n = baseCoeff (n + 1) := by
    simpa [vectorCoeff, shiftCoeff] using congrFun hc (n + 1)
  rw [← hn, neg_neg]

/-- Real limits determine the polynomial transform inside the disk. Its
coefficient energy is fixed by the scalar integral on the unit interval. -/
theorem baseEnergy_of_real_limits (p : ℕ → (ℕ →₀ ℝ))
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ j ≥ i,
      (∫ t in (0 : ℝ)..1, (polyVal (p j) t - polyVal (p i) t) ^ 2) ≤ ε)
    (hval : Tendsto (fun j => ∫ t in (0 : ℝ)..1, (polyVal (p j) t) ^ 2)
      atTop (𝓝 (∫ t in (0 : ℝ)..1, (fractInv t) ^ 2)))
    (hid : ∀ r : ℝ, 0 < r → r < 1 →
      Tendsto (fun i => 1 - (r : ℂ) * (∑' n : ℕ, (polySeq (p i) n : ℂ) * (r : ℂ) ^ n))
        atTop (𝓝 (diskProfile (r : ℂ)))) :
    BaseEnergy exactMass := by
  obtain ⟨v, hv⟩ := polyVector_limit p hc
  have he (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
      vectorProfile v (r : ℂ) = diskProfile (r : ℂ) := by
    have hnorm : ‖(r : ℂ)‖ < 1 := by
      rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    apply tendsto_nhds_unique (vectorProfile_limit hv hnorm)
    simpa only [vectorProfile, polyVector_apply] using hid r hr hr'
  refine baseEnergy_of_polynomials p hc ?_ hval
  intro n
  have hcont : Continuous (fun w : CoeffSpace => w n) :=
    (lp.lipschitzWith_one_eval (E := fun _ : ℕ => ℂ) 2 n).continuous
  rw [← vector_identification v he n]
  exact (hcont.tendsto v).comp hv

end PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

end
