import RHNative.CompactPrimeError
import RHNative.ZeroExclusion

/- Modified 27 December 2026 from AHVRRealCompleteness r2. Adapted from
PolarLandau.lean and OneSidedCriterion.lean, compact GRH, copyright 2026
Anthropic, PBC (Apache-2.0). See LICENSE, NOTICE and SOURCES.md. -/

namespace AHVRRealMini
open Filter
open scoped Topology

def CX_COMPLETENESS_R : Prop :=
  ∀ u : ℕ → ℝ, CauchySeq u → ∃ a : ℝ, Tendsto u atTop (𝓝 a)

-- The inclusion S → ℝ is a Cauchy net. The last occupied ε-bin contains a tail.
private theorem lub (h : CX_COMPLETENESS_R) {S : Set ℝ} (hne : S.Nonempty)
    (hb : BddAbove S) : ∃ a, IsLUB S a := by
  letI : Nonempty S := hne.to_subtype
  obtain ⟨b, hb⟩ := hb
  have hc : CauchySeq (Subtype.val : S → ℝ) := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    let f : S → ℤ := fun t => ⌊t.val / ε⌋
    have hu : BddAbove (Set.range f) := by
      refine ⟨⌊b / ε⌋, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact Int.floor_mono (div_le_div_of_nonneg_right (hb t.property) hε.le)
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := Int.exists_greatest_of_bdd
      (P := fun z => z ∈ Set.range f) (bddAbove_def.mp hu) (Set.range_nonempty f)
    refine ⟨p, fun t ht => ?_⟩
    have H : ⌊t.val / ε⌋ ≤ ⌊p.val / ε⌋ := hp _ (Set.mem_range_self t)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show p.val ≤ t.val from ht)),
      ← div_lt_one hε, sub_div]
    linarith only [Int.floor_le_iff.mp H, Int.floor_le (p.val / ε)]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, Tendsto (Subtype.val : S → ℝ) atTop (𝓝 a) :=
    @CompleteSpace.complete ℝ _ (Metric.complete_of_cauchySeq_tendsto (α := ℝ) h) _ hc
  have hm : Monotone (Subtype.val : S → ℝ) := fun _ _ hle => hle
  have hr : Set.range (Subtype.val : S → ℝ) = S := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · exact fun hx => ⟨⟨x, hx⟩, rfl⟩
  have hl := isLUB_of_tendsto_atTop hm ha
  rw [hr] at hl
  exact ⟨a, hl⟩

end AHVRRealMini

section
open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory Metric ProbabilityTheory
  Nat Topology ComplexOrder AnalyticOnNhd Real Calc

variable {E : ℝ → ℝ}

-- Sequential completeness gives the boundary of the Laplace convergence region.
lemma IsPolar.landauMini {r} (h : IsPolar E r)
    (hR : AHVRRealMini.CX_COMPLETENESS_R) {β : ℝ} (hβ : 0 < β) (hr : ∀ x, β < x → 0 ≤ (r x).re)
    (hw : ∀ᶠ v in atTop, E v ≤ ((β - 1) * v).exp) {ρ} (hρ : β < ρ.re) : r ρ = 0 := by
  obtain ⟨⟨m, C, Φ, M, hC, e, -, h⟩, Y, hY⟩ := h, eventually_atTop.1 hw
  let K := 1 ⊔ |C| * Y.exp ^ 2
  let μ := (volume.restrict (Ioi 0)).withDensity fun v ↦ (K * (β * v).exp - E v * v.exp).toNNReal
  let S := integrableExpSet (-|·|) μ; let Ψ s := K / (s - β) - Φ s
  have e s (u : 2 < s.re) (w : β - s.re < 0) : s.re ∈ S ∧ complexMGF (-|·|) μ s = Ψ s := by
    obtain ⟨i, j⟩ := (@integrableOn_exp_mul_complex_Ioi (β - s) w 0).const_mul K,
      integrableOn_laplace_of_abs_le m hC u
    refine ⟨((integrable_withDensity_iff_integrable_coe_smul (by fun_prop)).2 ((i.sub j).congr ?q)
      ).norm.congr (by simp), (integral_withDensity_eq_integral_smul (by fun_prop) _).trans (
      integral_congr_ae ?q ▸ by simp [integral_sub i j, integral_exp_mul_complex_Ioi, w]; grind)⟩
    filter_upwards [ae_restrict_mem (by simp)] with v u
    rw [coe_toNNReal, abs_of_pos u]
    simp [sub_mul, mul_assoc, ← Complex.exp_add]; rfl
    cases le_total Y v <;> [grw [hY, sub_mul, Real.exp_sub]; grw [le_of_abs_le (hC ..),
      ← one_le_exp]] <;> simp [field, *, u.out.le] <;> bound
  have H ρ u := ((ContinuousWithinAt.tendsto (by fun_prop (disch := aesop))).sub (h ρ
    (hβ.trans u))).congr fun z ↦ (.symm (mul_sub ..) : _ = _ * Ψ z)
  have hu : 2 + β ∈ upperBounds (insert β Sᶜ) := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with hx | hx
    · subst x
      linarith only [hβ]
    · change x ∉ S at hx
      apply le_of_not_gt
      intro hxgt
      have hx2 : (2 : ℝ) < x := by linarith only [hβ, hxgt]
      have hβx : β - x < 0 := by linarith only [hxgt]
      exact hx (e ⟨x, 0⟩ hx2 hβx).1
  obtain ⟨a, ha⟩ := AHVRRealMini.lub hR (Sᶜ.insert_nonempty β) ⟨2 + β, hu⟩
  clear hR hu
  obtain ⟨A, T⟩ := interior_maximal (fun x ↦ (·.not_ge.imp_symm (ha.1 <| .inr ·))) isOpen_Ioi,
    ((hasDerivAt_id' a).ofReal_comp.tendsto_nhdsNE one_ne_zero).mono_left (nhdsGT_le_nhdsNE a)
  obtain ⟨N : Meromorphic Ψ, G⟩ := fun _ ↦ by fun_prop, analyticOnNhd_complexMGF.mono (@A ·.re)
  have I {ρ} hρ := eventuallyEq_iff_sub.2 <| meromorphicOrderAt_eq_top_iff.1 <| ((
   N.meromorphicOn.fun_sub G.meromorphicOn).meromorphicOrderAt_ne_top_of_isPreconnected (x := ρ)
   (convex_halfSpace_re_gt a).isPreconnected hρ (by grind : a < re ⟨a ⊔ β + 3, 0⟩)).mtr <|
   meromorphicOrderAt_eq_top_iff.2 (mem_nhdsWithin.2 ⟨_, isOpen_re_gt (2 + β), by clear hr; grind⟩)
  obtain rfl | p := (ha.1 (.inl rfl)).eq_or_lt
  simpa using tendsto_nhds_unique ((H ρ hρ).congr' (I hρ).mul_left)
    (tendsto_inf_left (.mul (.sub_const le_rfl ρ) (G _ hρ).continuousAt))
  have J := (T.eventually (N a).eventually_analyticAt).mp (mem_inf_of_right
    fun z u B ↦ (B.frequently_eq_iff_eventually_eq (G _ u)).1 (I u).frequently)
  obtain ⟨ε, o, D⟩ := (MeromorphicAt.analyticAt (by fun_prop) (continuousWithinAt_compl_self.1
    ((H a p).trans_eq congr(𝓝 $((ge_of_tendsto ((H a p).comp T) (J.mp (mem_inf_of_right fun z u B ↦
    by simp [B.self_of_nhds, complexMGF_ofReal, mul_nonneg, u.out.le, mgf_nonneg]))).eq_of_not_lt'
    (·.1.not_ge (by simp_all))))))).exists_ball_analyticOnNhd
  obtain ⟨z, J, w, g⟩ := (J.and (Ioo_mem_nhdsGT (by bound : a < ε / 2 + a))).exists
  obtain ⟨⟨σ, n, v⟩, _⟩ := ha.exists_between (max_lt p (sub_left_lt_of_lt_add g)),
    integrable_pow_mul_exp_of_mem_interior_integrableExpSet (A w)
  use n.elim (by order) <| absurd ⟨by fun_prop, (((lintegral_tsum (by fun_prop)).trans (tsum_congr
   fun k ↦ ?_)).trans_lt
    ((summable_taylor_of_removable σ (D.mono (ball_half_subset ↑z ?_)) ?_).mapL reCLM
   ).tsum_ofReal_lt_top).trans_le' <| lintegral_mono fun y ↦ ((NormedSpace.exp_series_hasSum_exp'
   (𝕂 := ℝ) ((σ - z) * -|y|)).mul_right (z * -|y|).exp).tsum_eq.trans ?_ ▸ enorm_tsum_le_tsum_enorm⟩
  rw [EventuallyEq.iteratedDeriv_eq k J, iteratedDeriv_complexMGF]
  simp_rw [← integral_smul, smul_eq_mul, ← ofReal_natCast, mul_pow, mul_assoc]
  rw_mod_cast [← ofReal_integral_norm_eq_lintegral_enorm (by fun_prop)]
  all_goals simp [← mul_pow, ← mul_assoc, ← neg_mul, dist_eq_norm, ← ofReal_sub,
    ← exp_eq_exp_ℝ, ← Real.exp_add]; clear e H; grind

end

section
open Complex Filter Nat Real Set MeasureTheory Topology

lemma AHVRRealMini.nonzero (hR : AHVRRealMini.CX_COMPLETENESS_R) {M} [NeZero M] {a : ZMod M} {β} (hβ : 1 / 2 < β)
  (ha : IsUnit a) (h : ∀ d : Primes, d = a → (d.1 % 8 = 7 ∧ M.Coprime d) ∧ ∀ᶠ x in atTop, primeError
  d M x ≤ x ^ (β - 1)) ρ (hρ : β < ρ.re) (χ : DirichletCharacter ℂ M) : entireL χ ρ ≠ 0 := by
  let ⟨d, e, hZ⟩ := exists_entireL_quadTwist_ne_zero |ρ.im| hβ ha (by grind)
  use by_cases (entireL_ne_zero χ) (flip ?_ (((h d e).1.elim isPolar_primeError).landauMini hR (by bound)
    (le_total · 1 |>.rec ?_ ?_) (.mono (tendsto_exp_atTop (h d e).2) (by simp [exp_mul, mul_comm]))
    hρ)) <;> simp +contextual (maxDischargeDepth := 3) [le_of_lt, div_re,
    (tendsto_sub_mul_logDeriv_entireL _).1.2, *, normSq, entireL_ne_zero, (hβ.trans hρ).trans',
    ← cast_sum, tendsto_sub_mul_logDeriv_entireL, ne_of_apply_ne re, ne_of_gt]; bound

end
