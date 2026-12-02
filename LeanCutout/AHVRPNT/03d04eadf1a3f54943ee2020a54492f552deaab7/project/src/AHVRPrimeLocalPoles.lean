import AHVRPrimeZeroSupport
import AHVRPrimeZeroResidue
import AHVRPrimeSpectralResponse

/-! On a compact set of ordinates, subtract the principal parts of the finitely many
critical-line zeros. The remaining analytic germs have zero real boundary values
when the logarithmic derivative is purely imaginary on the regular part of the line.
The finite pole sum then recovers the zero statistic under horizontal smoothing. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology CompactlySupported

namespace AHVR.PrimeReconstruction

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

private def poleSum (Z : Finset ℝ) (s : ℂ) : ℂ :=
  ∑ r ∈ Z, (multiplicity χ r : ℂ) / (s - criticalPoint r)

private theorem criticalPoint_injective : Function.Injective criticalPoint :=
  fun _ _ h => by simpa only [criticalPoint_im] using congrArg Complex.im h

private theorem poleSum_axis (Z : Finset ℝ) (u : ℝ) : (poleSum χ Z (criticalPoint u)).re = 0 := by
  simp [poleSum, Complex.div_re, criticalPoint, Complex.mul_re]

private theorem local_poles (Z : Finset ℝ) (u : ℝ) (hz : Character.completion χ (criticalPoint u) = 0 → u ∈ Z) :
    ∃ G : ℂ → ℂ, ContinuousAt G (criticalPoint u) ∧
      ∀ᶠ z in 𝓝[≠] (criticalPoint u), Character.completion χ z ≠ 0 ∧
        characterResponse χ z - poleSum χ Z z = G z := by
  classical
  let c := criticalPoint u
  obtain ⟨g, hg, he⟩ := GlobalTheory.logDeriv_eq_order_div_add_analytic (Character.completion χ) c
    ((Character.completion_differentiable χ).analyticAt c)
    (fun h => completion_order_finite χ c (analyticOrderAt_eq_top.mpr h))
  refine ⟨fun z => g z - poleSum χ (Z.erase u) z, hg.continuousAt.sub ?_, ?_⟩
  · apply tendsto_finsetSum
    intro r hr
    exact continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr (criticalPoint_injective.ne (Finset.ne_of_mem_erase hr).symm))
  · filter_upwards [he] with z h
    refine ⟨h.1, ?_⟩
    have heq := h.2
    change characterResponse χ z = (multiplicity χ u : ℂ) / (z - c) + g z at heq
    rw [heq]
    by_cases hu : u ∈ Z
    · rw [poleSum, ← Finset.sum_erase_add _ _ hu, ← poleSum]
      ring
    · have hzero : multiplicity χ u = 0 := by
        by_contra hn
        exact hu (hz ((multiplicity_pos_iff χ u).mp (Nat.pos_of_ne_zero hn)))
      simp [Finset.erase_eq_of_notMem hu, hzero]

private theorem criticalPoint_punctured (u : ℝ) :
    Tendsto criticalPoint (𝓝[≠] u) (𝓝[≠] criticalPoint u) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(criticalPoint_continuous.tendsto u).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx using criticalPoint_injective.ne hx

private theorem regular_axis_value
    (haxis : ∀ t, Character.completion χ (criticalPoint t) ≠ 0 → (characterResponse χ (criticalPoint t)).re = 0)
    (Z : Finset ℝ) (u : ℝ) {G : ℂ → ℂ} (hg : ContinuousAt G (criticalPoint u))
    (hlocal : ∀ᶠ z in 𝓝[≠] (criticalPoint u), Character.completion χ z ≠ 0 ∧
        characterResponse χ z - poleSum χ Z z = G z) : (G (criticalPoint u)).re = 0 := by
  have he : (fun t => (G (criticalPoint t)).re) =ᶠ[𝓝[≠] u] fun _ => 0 := by
    filter_upwards [(criticalPoint_punctured u).eventually hlocal] with t ht
    rw [← ht.2, Complex.sub_re, haxis t ht.1, poleSum_axis, sub_zero]
  have hlim := ((Complex.continuous_re.continuousAt.comp hg).comp (criticalPoint_continuous.continuousAt (x := u))).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] u ≤ 𝓝 u)
  exact tendsto_nhds_unique (hlim.congr' he) tendsto_const_nhds

/-- Compactness makes the local decay of the regular real part uniform over the test support. -/
private theorem regular_uniform
    (haxis : ∀ t, Character.completion χ (criticalPoint t) ≠ 0 → (characterResponse χ (criticalPoint t)).re = 0)
    {K : Set ℝ} (hK : IsCompact K) (Z : Finset ℝ)
    (hz : ∀ t ∈ K, Character.completion χ (criticalPoint t) = 0 → t ∈ Z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ t ∈ K,
      |(characterResponse χ (responsePoint X t) - poleSum χ Z (responsePoint X t)).re| < ε := by
  let path (v : ℝ × ℝ) := chart v.1 v.2
  have hc : Continuous path := by
    change Continuous (fun v : ℝ × ℝ => Complex.mk (1/2+v.1) v.2)
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  have he : ∀ᶠ a : ℝ in 𝓝 0, ∀ t ∈ K, 0 < a →
      |(characterResponse χ (chart a t) - poleSum χ Z (chart a t)).re| < ε := by
    apply hK.eventually_forall_of_forall_eventually
    intro t ht
    obtain ⟨G, hG, hlocal⟩ := local_poles χ Z t (hz t ht)
    have hzero := regular_axis_value χ haxis Z t hG hlocal
    have hc0 : Tendsto path (𝓝 (0, t)) (𝓝 (criticalPoint t)) := by
      simpa only [path, chart_eq_criticalPoint_add, Complex.ofReal_zero, add_zero] using hc.tendsto (0,t)
    have hl := hc0.eventually (eventually_nhdsWithin_iff.mp hlocal)
    have hsmall : ∀ᶠ v in 𝓝 ((0 : ℝ),t), |(G (path v)).re| < ε := by
      exact ((continuous_abs.continuousAt.comp (Complex.continuous_re.continuousAt.comp hG)).tendsto.comp hc0).eventually_lt_const
        (show |(G (criticalPoint t)).re| < ε by simpa [hzero] using hε)
    filter_upwards [hl,hsmall] with v hv hb
    intro ha
    have hn : path v ≠ criticalPoint t := by
      intro hx
      have hh := congrArg Complex.re hx
      change 1 / 2 + v.1 = (criticalPoint t).re at hh
      simp only [criticalPoint, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero] at hh
      linarith
    change |(characterResponse χ (path v) - poleSum χ Z (path v)).re| < ε
    simpa only [(hv hn).2] using hb
  filter_upwards [width_tendsto_zero.eventually he, width_eventually_pos] with X hX hp
  exact fun t ht => hX t ht hp

private theorem poleSum_chart (Z : Finset ℝ) (a t : ℝ) :
    (poleSum χ Z (chart a t)).re =
      ∑ r ∈ Z, (multiplicity χ r : ℝ) * (a / ((t-r)^2 + a^2)) := by
  rw [poleSum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Complex.div_re, Complex.normSq_apply]
  simp [chart, criticalPoint, Complex.mul_re, Complex.mul_im, div_eq_mul_inv, sq,
    add_comm, mul_assoc]

/-- Count each ordinate once for every unit of its analytic multiplicity. -/
private theorem poleSum_limit (Z : Finset ℝ) (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => weightedStatistic (fun t => (poleSum χ Z (responsePoint X t)).re) f)
      atTop (𝓝 (∑ r ∈ Z, (multiplicity χ r : ℝ) * f r)) := by
  classical
  let ι := Σ r : Z, Fin (multiplicity χ r)
  let γ : ι → ℝ := fun i => i.1
  have count (g : ℝ → ℝ) : (∑' i, g (γ i)) = ∑ r ∈ Z, (multiplicity χ r : ℝ) * g r := by
    rw [tsum_fintype]
    change (∑ i : Σ r : Z, Fin (multiplicity χ r), g i.1) = _
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact Finset.sum_attach Z (fun r => (multiplicity χ r : ℝ) * g r)
  have h := poisson_spectrum_weak_limit γ ((hasSum_fintype _).summable) (f : ℝ → ℝ)
    f.continuous f.hasCompactSupport width_tendsto_zero width_eventually_pos
  rw [count] at h
  apply h.congr
  intro X
  unfold weightedStatistic
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  change _ = f t * (poleSum χ Z (chart (width X) t)).re
  rw [poleSum_chart]
  exact congrArg (fun z : ℝ => f t * z) (count fun r => width X / ((t-r)^2 + (width X)^2))

/-- Local boundary reconstruction from finitely many principal parts on the support of the test. -/
theorem zeroStatistic_from_symmetric_logDerivative
    (haxis : ∀ t, Character.completion χ (criticalPoint t) ≠ 0 → (characterResponse χ (criticalPoint t)).re = 0)
    (hcont : ∀ X : ℕ, 2 ≤ X → Continuous (exactResponse χ X)) (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => weightedStatistic (exactResponse χ X) f) atTop (𝓝 (zeroStatistic χ f)) := by
  classical
  let K := tsupport (f : ℝ → ℝ)
  have hc : IsCompact K := f.hasCompactSupport
  let Z := (finite_zeros_on_compact χ hc).toFinset
  have hz (t : ℝ) (ht : t ∈ K) (h : Character.completion χ (criticalPoint t) = 0) : t ∈ Z :=
    (finite_zeros_on_compact χ hc).mem_toFinset.mpr ⟨ht,h⟩
  have hzsum : zeroStatistic χ f = ∑ r ∈ Z, (multiplicity χ r : ℝ) * f r := by
    apply tsum_eq_sum
    intro t ht
    by_cases h : f t = 0
    · simp [h]
    · have hzero : multiplicity χ t = 0 := by
        by_contra hn
        exact ht (hz t (subset_tsupport (f : ℝ → ℝ) h) ((multiplicity_pos_iff χ t).mp (Nat.pos_of_ne_zero hn)))
      simp [hzero]
  let P (X : ℕ) (t : ℝ) := (poleSum χ Z (responsePoint X t)).re
  let rem (X : ℕ) (t : ℝ) := exactResponse χ X t - P X t
  have hbase := (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport (μ := volume)).norm
  let M := ∫ t : ℝ, ‖f t‖
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  have hrem : Tendsto (fun X : ℕ => ∫ t : ℝ, f t * rem X t) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ := ε / (M + 1)
    have hden : 0 < M + 1 := by linarith
    have hδ : 0 < δ := div_pos hε hden
    filter_upwards [regular_uniform χ haxis hc Z hz hδ] with X hX
    rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ t : ℝ, ‖f t‖ * δ := by
        apply norm_integral_le_of_norm_le (hbase.mul_const δ)
        filter_upwards with t
        by_cases ht : f t = 0
        · simp [ht]
        · rw [norm_mul]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact (hX t (subset_tsupport (f : ℝ → ℝ) ht)).le
      _ = M * δ := integral_mul_const δ _
      _ < ε := by
        rw [show M * δ = (M * ε) / (M+1) by simp [δ, mul_div_assoc], div_lt_iff₀ hden]
        linarith
  have hP (X : ℕ) (hX : 2 ≤ X) : Continuous (P X) := by
    have hw := width_pos hX
    change Continuous (fun t => (poleSum χ Z (chart (width X) t)).re)
    simp_rw [poleSum_chart]
    apply continuous_finsetSum
    intro r _
    exact continuous_const.mul (continuous_const.div (by fun_prop) (fun t => by positivity))
  rw [hzsum]
  have h := (hrem.const_mul Real.pi⁻¹).add (poleSum_limit χ Z f)
  simp only [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with X hX
  have htrue : Integrable (fun t : ℝ => f t * exactResponse χ X t) volume :=
    (f.continuous.mul (hcont X hX)).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  have hpole : Integrable (fun t : ℝ => f t * P X t) volume :=
    (f.continuous.mul (hP X hX)).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  change Real.pi⁻¹ * (∫ t, f t * (exactResponse χ X t - P X t)) +
    Real.pi⁻¹ * (∫ t, f t * P X t) = Real.pi⁻¹ * ∫ t, f t * exactResponse χ X t
  simp only [mul_sub, integral_sub htrue hpole]
  ring

end AHVR.PrimeReconstruction
