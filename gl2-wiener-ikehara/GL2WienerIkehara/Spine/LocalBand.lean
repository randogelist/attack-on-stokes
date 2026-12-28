import GL2WienerIkehara.Spine.Coefficients

/-! A uniform bound on a short band about the real pole. All frequencies
outside this band are unrestricted. -/

set_option autoImplicit false
noncomputable section

namespace GL2WienerIkehara
open GL2Improvement.Boundary Complex Filter MeasureTheory FourierTransform
open scoped Topology

/-- Only the origin germ enters this bound. -/
theorem origin_band {H : ℂ → ℂ} {m : ℝ} (h0 : PoleAt H 0 m) :
    ∃ r K : ℝ, 0 < r ∧ ∀ᶠ σ : ℝ in 𝓝[>] 1, ∀ t : ℝ, |t| < r →
      ‖H ((σ : ℂ) + t * I) - (m : ℂ) / ((σ : ℂ) + t * I - 1)‖ ≤ K := by
  obtain ⟨g, hg, he⟩ := h0
  have he0 : edge 0 = 1 := by simp [edge]
  rw [he0] at hg he
  let Z : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + p.2 * I
  have hZ : Tendsto Z (𝓝 ((1, 0) : ℝ × ℝ)) (𝓝 1) := by
    have hc : Continuous Z := by unfold Z; fun_prop
    simpa [Z] using hc.tendsto ((1, 0) : ℝ × ℝ)
  have hbd : ∀ᶠ z in 𝓝 (1 : ℂ), ‖g z‖ < ‖g 1‖ + 1 :=
    hg.continuousAt.norm.tendsto.eventually_lt tendsto_const_nhds (lt_add_one _)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hZ.eventually (he.and hbd))
  refine ⟨r, ‖g 1‖ + 1, hr, ?_⟩
  have hn : ∀ᶠ σ : ℝ in 𝓝[>] 1, dist σ 1 < r :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr)
  filter_upwards [hn, self_mem_nhdsWithin] with σ hσ hgt
  have hσ' : 1 < σ := hgt
  intro t ht
  have hp : (σ,t) ∈ Metric.ball ((1,0) : ℝ × ℝ) r := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt hσ (by simpa using ht)
  obtain ⟨hval, hnorm⟩ := hball (σ,t) hp
  have hright : 1 < (Z (σ,t)).re := by simp [Z, hσ']
  change ‖H (Z (σ,t)) - (m : ℂ) / (Z (σ,t) - 1)‖ ≤ ‖g 1‖ + 1
  rw [hval hright, add_sub_cancel_left]
  exact hnorm.le

/-- The bound is uniform in x. The neighborhood of 1 may depend on x. -/
theorem filtered_band_bound {c : ℕ → ℝ} {H : ℂ → ℂ} {m K r : ℝ}
    (hexp : Expansion c H) (ψ : CS 2 ℂ)
    (hsupp : ∀ t : ℝ, ψ t ≠ 0 → |t| < r)
    (hband : ∀ᶠ σ : ℝ in 𝓝[>] 1, ∀ t : ℝ, |t| < r →
      ‖H ((σ : ℂ) + t * I) - (m : ℂ) / ((σ : ℂ) + t * I - 1)‖ ≤ K) :
    ∃ B : ℝ, ∀ x : ℝ, 1 ≤ x → ∀ᶠ σ : ℝ in 𝓝[>] 1,
      ‖∑' n : ℕ, LSeries.term (coeff c) σ n *
        𝓕 ψ.toFun (1 / (2 * Real.pi) * Real.log (n / x))‖ ≤ B := by
  let G : ℂ → ℂ := fun z => H z - (m : ℂ) / (z - 1)
  have hG : Set.EqOn G (fun z => LSeries (coeff c) z - (m : ℂ) / (z - 1))
      {z : ℂ | 1 < z.re} := by
    intro z hz
    simp only [G, (hasSum_shifted hexp (s := z) hz).LSeries_eq]
  let F : ℝ → ℂ := fun u => 𝓕 ψ.toFun (u / (2 * Real.pi))
  have hF : Integrable (fun u => ‖F u‖) := integrable_norm_fourier_scaled_of_CS2 ψ
  let M := ‖(m : ℂ)‖ * ∫ u, ‖F u‖
  refine ⟨K * (∫ t, ‖ψ t‖) + (M + 1), ?_⟩
  intro x hx
  let P : ℝ → ℂ := fun σ => (m : ℂ) * ((x ^ (1 - σ) : ℝ) : ℂ) *
    ∫ u in Set.Ici (-Real.log x), (Real.exp (-u * (σ - 1)) : ℂ) * F u
  have hP : Tendsto P (𝓝[>] 1)
      (𝓝 ((m : ℂ) * ∫ u in Set.Ici (-Real.log x), F u)) :=
    limiting_fourier_lim2 (x := x) m (W21.ofCS2 ψ) hx
  have hM : ‖(m : ℂ) * ∫ u in Set.Ici (-Real.log x), F u‖ ≤ M := by
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_integral_le_integral_norm F).trans ?_
    exact setIntegral_le_integral hF (Filter.Eventually.of_forall fun _ => norm_nonneg _)
  have hP' : ∀ᶠ σ : ℝ in 𝓝[>] 1, ‖P σ‖ < M + 1 :=
    hP.norm.eventually_lt tendsto_const_nhds (hM.trans_lt (lt_add_one M))
  have hψ : Integrable (fun t => ‖ψ t‖) :=
    (ψ.h1.continuous.integrable_of_hasCompactSupport ψ.h2).norm
  filter_upwards [hP', hband, self_mem_nhdsWithin] with σ hp hb hσ
  have hσ' : 1 < σ := hσ
  have htail :
      ‖∫ t : ℝ, G ((σ : ℂ) + t * I) * ψ t * (x : ℂ) ^ ((t : ℂ) * I)‖ ≤
        K * ∫ t : ℝ, ‖ψ t‖ := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hψ.const_mul K) (Eventually.of_forall fun t => ?_)
    by_cases h : ψ t = 0
    · simp [h]
    · rw [norm_mul, norm_mul, norm_x_cpow_it x t (zero_lt_one.trans_le hx), mul_one]
      exact mul_le_mul_of_nonneg_right (hb t (hsupp t h)) (norm_nonneg _)
  have heq := limiting_fourier_aux (f := coeff c) (A := m) (G := G)
    hG (summable_nterm hexp) ψ hx σ hσ'
  rw [sub_eq_iff_eq_add.mp heq]
  exact (norm_add_le _ _).trans (add_le_add htail hp.le)

end GL2WienerIkehara
end
