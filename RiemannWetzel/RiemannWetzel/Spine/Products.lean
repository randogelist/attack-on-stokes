import RiemannWetzel.Spine.Definitions
import RiemannWetzel.Spine.Interpolation

/-! BX04. Products indexed by occurrences. All bounds apply also to the unmoved table. -/
noncomputable section
namespace RiemannWetzel.Spectrum
open Filter Set
open scoped Topology ComplexConjugate Uniformity
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem restore (x : ℂ) : 1 + (x - 1) = x := by ring

variable (D : Spectrum) {b : Config}

theorem factor_estimate (hb : D.Box b) (z : ℂ) (i : ℕ) :
    ‖D.factor b z i - 1‖ ≤ (‖z - half‖ ^ 2 + 1) * (D.a i)⁻¹ := by
  have hd := D.den_pos i
  have hn : (D.den i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have he : |b i - D.den i| ≤ 1 := by
    obtain ⟨hl, hu⟩ := abs_le.mp (D.strip i)
    unfold den
    exact abs_le.mpr ⟨by nlinarith [(hb i).1], by nlinarith [(hb i).2.1, sq_nonneg (D.δ i)]⟩
  have hid : D.factor b z i - 1 =
      ((z - half)^2 + ((b i - D.den i : ℝ) : ℂ)) / (D.den i : ℂ) := by
    rw [factor, Complex.ofReal_sub, ← add_sub_assoc, sub_div, div_self hn]
  rw [hid, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, ← div_eq_mul_inv]
  refine div_le_div₀ (by positivity) ?_ (D.a_pos i) ?_
  · refine (norm_add_le _ _).trans ?_
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact add_le_add le_rfl he
  · exact le_add_of_nonneg_right (sq_nonneg _)

theorem majorant (R : ℝ) : Summable (fun i => (R^2+1) * (D.a i)⁻¹) :=
  D.summable.mul_left _

theorem factor_summable (hb : D.Box b) (z : ℂ) :
    Summable (fun i => ‖D.factor b z i - 1‖) :=
  (D.majorant ‖z-half‖).of_nonneg_of_le (fun _ => norm_nonneg _) (D.factor_estimate hb z)

theorem normal_product (hb : D.Box b) (R : ℝ) :
    HasProdLocallyUniformlyOn (fun i z => D.factor b z i)
      (fun z => ∏' i, D.factor b z i) (Metric.ball half R) := by
  have h := Summable.hasProdLocallyUniformlyOn_one_add (K := Metric.ball half R)
    (f := fun i z => D.factor b z i - 1) Metric.isOpen_ball (D.majorant R)
    (Filter.Eventually.of_forall fun i z hz => by
      have hz' : ‖z-half‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      exact (D.factor_estimate hb z i).trans
        (mul_le_mul_of_nonneg_right
          (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hz'.le 2) le_rfl)
          (inv_nonneg.mpr (D.a_pos i).le)))
    (fun i => by unfold factor; fun_prop)
  simpa only [restore] using h

theorem bx04_entire (hb : D.Box b) : Differentiable ℂ (D.curve b) := by
  intro z
  let R := ‖z - half‖ + 1
  have hm : z ∈ Metric.ball half R := by simp [Metric.mem_ball, R, dist_eq_norm]
  have hprod : DifferentiableOn ℂ (fun y => ∏' i, D.factor b y i) (Metric.ball half R) :=
    (D.normal_product hb R).differentiableOn
      (.of_forall fun I => by
        simpa [Finset.prod_fn] using
          (show DifferentiableOn ℂ (fun y => ∏ i ∈ I, D.factor b y i) (Metric.ball half R) from
            DifferentiableOn.fun_finsetProd (f := fun (i : ℕ) y => D.factor b y i) (u := I)
              (fun i _ => by unfold factor; fun_prop)))
      Metric.isOpen_ball
  exact (differentiableAt_const _).mul (hprod.differentiableAt (Metric.isOpen_ball.mem_nhds hm))

theorem factor_product (hb : D.Box b) (z : ℂ) : Multipliable (D.factor b z) := by
  simpa only [restore] using
    (multipliable_one_add_of_summable (f := fun i => D.factor b z i - 1)
      (D.factor_summable hb z))

theorem bx04_symmetry (hb : D.Box b) : RealEven (D.curve b) := by
  constructor
  · intro s
    unfold curve
    congr 1
    apply tprod_congr
    intro i
    rw [factor, factor, show 1 - s - half = -(s - half) by unfold half; ring, neg_sq]
  · intro s
    change D.curve b (conj s) = conj (D.curve b s)
    have hhalf : conj half = half := by
      simp only [half, map_div₀, map_one, map_ofNat]
    have hc : conj (xi half) = xi half := by rw [← xi_conj, hhalf]
    rw [curve, curve, map_mul, hc, (D.factor_product hb s).map_tprod (starRingEnd ℂ)
      (by fun_prop)]
    congr 1
    apply tprod_congr
    intro n
    simp [factor, map_div₀, hhalf]

theorem bx04_zero (hb : D.Box b) (s : ℂ) :
    D.curve b s = 0 ↔ ∃ n, (s - half)^2 + (b n : ℂ) = 0 := by
  have hn (i : ℕ) : (D.den i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D.den_pos i).ne'
  constructor
  · intro hz
    by_contra! h
    have hh : ∀ i, 1 + (D.factor b s i - 1) ≠ 0 := by
      intro i
      rw [restore]
      exact div_ne_zero (h i) (hn i)
    have ht := tprod_one_add_ne_zero_of_summable hh (D.factor_summable hb s)
    simp only [restore] at ht
    exact mul_ne_zero xi_half_ne ht hz
  · rintro ⟨i, hi⟩
    have hfi : D.factor b s i = 0 := by rw [factor, hi, zero_div]
    have ht : HasProd (D.factor b s) 0 := hasProd_zero_of_exists_eq_zero ⟨i, hfi⟩
    rw [curve, ht.tprod_eq, mul_zero]

theorem bx04_line (hb : D.Box b) : OnLine (D.curve b) := by
  intro s hs
  obtain ⟨i, hi⟩ := (D.bx04_zero hb s).mp hs
  have hr := congrArg Complex.re hi
  have hm := congrArg Complex.im hi
  have hp := (D.a_pos i).trans_le (hb i).1
  simp [half, pow_two, Complex.mul_re, Complex.mul_im] at hr hm
  by_contra h
  have he : (s.re - 1/2) * s.im = 0 := by linarith
  have hs0 := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h)
  rw [hs0] at hr
  nlinarith [sq_nonneg (s.re - 1 / 2)]

theorem bx04_center (hb : D.Box b) : D.curve b half ≠ 0 := by
  intro hz
  obtain ⟨i, hi⟩ := (D.bx04_zero hb half).mp hz
  have hp := (D.a_pos i).trans_le (hb i).1
  simp at hi
  exact hp.ne' hi

theorem bx04_nonzero (hb : D.Box b) : D.curve b ≠ 0 :=
  fun h => D.bx04_center hb (congrFun h half)

theorem bx04_bands (hb : D.Box b) : FiniteBands (D.curve b) := by
  intro T
  have ha := Complex.analyticOnNhd_univ_iff_differentiable.mpr (D.bx04_entire hb)
  let K := Metric.closedBall (0 : ℂ) (1 + T)
  have hc : IsCompact K := isCompact_closedBall _ _
  have hd : D.curve b ⁻¹' ({0} : Set ℂ)ᶜ ∈ codiscreteWithin K :=
    (Filter.codiscreteWithin_mono (subset_univ K))
      (ha.preimage_zero_mem_codiscrete (D.bx04_center hb))
  refine (hc.finite_sdiff_of_mem_codiscreteWithin hd).subset ?_
  rintro s ⟨hz, hi, hT⟩
  refine ⟨?_, ?_⟩
  · change s ∈ Metric.closedBall (0 : ℂ) (1 + T)
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
    rw [D.bx04_line hb s hz, abs_of_pos hi, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  · simpa only [mem_preimage, mem_compl_iff, mem_singleton_iff, not_not] using hz

/-- Dominated convergence with the spatial point moving as well as the zeros. -/
theorem joint_limit {ι : Type*} {l : Filter ι} {c : ι → Config} {u : ι → ℂ}
    {s : ℂ} (ht : Tendsto c l (𝓝 b)) (hz : Tendsto u l (𝓝 s))
    (hok : ∀ᶠ i in l, D.Box (c i)) :
    Tendsto (fun j => D.curve (c j) (u j)) l (𝓝 (D.curve b s)) := by
  let R := ‖s - half‖ + 1
  have hb : ∀ᶠ j in l, ‖u j - half‖ < R :=
    ((hz.sub tendsto_const_nhds).norm).eventually (gt_mem_nhds (by dsimp [R]; linarith))
  have hterm (i : ℕ) :
      Tendsto (fun j => D.factor (c j) (u j) i - 1) l (𝓝 (D.factor b s i - 1)) := by
    have hc : Tendsto (fun j => (c j i : ℂ)) l (𝓝 (b i : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((continuous_apply i).continuousAt.tendsto.comp ht)
    exact ((((hz.sub tendsto_const_nhds).pow 2).add hc).div_const _).sub tendsto_const_nhds
  have hbound : ∀ᶠ j in l, ∀ i, ‖D.factor (c j) (u j) i - 1‖ ≤ (R^2+1)*(D.a i)⁻¹ := by
    filter_upwards [hb, hok] with j hj hbox
    intro i
    exact (D.factor_estimate hbox _ i).trans
      (mul_le_mul_of_nonneg_right
        (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hj.le 2) le_rfl)
        (inv_nonneg.mpr (D.a_pos i).le))
  have hh := tendsto_tprod_one_add_of_dominated_convergence
    (f := fun j i => D.factor (c j) (u j) i - 1) (g := fun i => D.factor b s i - 1)
    (D.majorant R) hterm hbound
  simp only [restore] at hh
  exact tendsto_const_nhds.mul hh

theorem curve_jet_continuity {ok : Config → Prop} (hok : ∀ b, ok b → D.Box b) :
    JetContinuity ok D.curve := by
  intro b hb z k
  let p := 𝓝[{c | ok c}] b
  have hbase : TendstoLocallyUniformlyOn D.curve (D.curve b) p univ := by
    apply isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    intro x _
    have ht : Tendsto (fun y : Config × ℂ => D.curve y.1 y.2)
        (p ×ˢ 𝓝 x) (𝓝 (D.curve b x)) := by
      apply D.joint_limit (tendsto_fst.mono_right nhdsWithin_le_nhds) tendsto_snd
      exact tendsto_fst.eventually
        (show ∀ᶠ c in p, D.Box c from
          Filter.mem_of_superset self_mem_nhdsWithin fun c hc => hok c hc)
    have hfirst : Tendsto (fun y : Config × ℂ => D.curve b y.2)
        (p ×ˢ 𝓝 x) (𝓝 (D.curve b x)) :=
      ((D.bx04_entire (hok b hb)).continuous.tendsto x).comp tendsto_snd
    exact (hfirst.prodMk_nhds ht).mono_right (nhds_le_uniformity _)
  have hall (j : ℕ) : TendstoLocallyUniformlyOn (fun c => iteratedDeriv j (D.curve c))
      (iteratedDeriv j (D.curve b)) p univ := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using hbase
    | succ j ih =>
      have hdiff : ∀ᶠ c in p, DifferentiableOn ℂ (iteratedDeriv j (D.curve c)) univ := by
        apply Filter.mem_of_superset self_mem_nhdsWithin
        intro c hc
        exact (ContDiff.differentiable_iteratedDeriv' j
          (D.bx04_entire (hok c hc)).contDiff).differentiableOn
      simpa only [Function.comp_def, iteratedDeriv_succ] using ih.deriv hdiff isOpen_univ
  exact (hall k).tendsto_at (mem_univ z)

end RiemannWetzel.Spectrum
end
