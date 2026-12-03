import Spine.Bridges.GraphFourierOrbits
import Spine.Bridges.WR05C_L5_TRACE_Native
import Mathlib.Analysis.Calculus.MeanValue

namespace AttackOnStokes.Bridges.GraphPhaseRegularity
open MeasureTheory Set Filter FourierTrace
open scoped ENNReal Topology ContDiff InnerProductSpace ComplexConjugate

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}

private def phase (k : ℂ) (h : ℝ) := Complex.exp ((h : ℂ)*k)

private theorem phase_norm {k : ℂ} (hk : k.re = 0) (h : ℝ) : ‖phase k h‖ = 1 := by
  simp [phase,Complex.norm_exp,Complex.mul_re,hk]

private theorem phase_deriv (k : ℂ) (h : ℝ) :
    HasDerivAt (phase k) (phase k h*k) h := by
  change HasDerivAt (fun y : ℝ => Complex.exp ((y : ℂ)*k)) (Complex.exp ((h : ℂ)*k)*k) h
  simpa [Function.comp_def] using
    ((Complex.hasDerivAt_exp ((h : ℂ)*k)).comp (h : ℂ) ((hasDerivAt_id (h : ℂ)).mul_const k)).comp_ofReal

private theorem phase_slope_bound {k : ℂ} (hk : k.re = 0) (h u : ℝ) :
    ‖phase k (h+u)-phase k h‖ ≤ ‖k‖ * ‖u‖ := by
  have B := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := phase k) (fun x _ => (phase_deriv k x).differentiableAt)
    (fun x _ => by rw [(phase_deriv k x).deriv,norm_mul,phase_norm hk,one_mul])
    (mem_univ h) (mem_univ (h+u))
  simpa using B

private theorem sq_norm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (a : Lp V 2 μ) : ‖a‖^2 = ∫ ξ, ‖a ξ‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)

/-- Strong L² convergence follows from pointwise convergence of actual error representatives
and an integrable majorant for their squared norms. -/
theorem strongLimit {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {ι : Type*} (l : Filter ι) [l.IsCountablyGenerated]
    (U : ι → Lp V 2 μ) (b : Lp V 2 μ) (err : ι → Ω → V)
    (repr : ∀ i, ⇑(U i - b) =ᵐ[μ] err i) (bound : Ω → ℝ)
    (hbound : Integrable bound μ) (dom : ∀ᶠ i in l, ∀ᵐ ξ ∂μ, ‖err i ξ‖^2 ≤ bound ξ)
    (lim : ∀ ξ, Tendsto (fun i => err i ξ) l (𝓝 0)) : Tendsto U l (𝓝 b) := by
  have sm (i : ι) := (Lp.aestronglyMeasurable (U i-b)).congr (repr i)
  have he (i : ι) : ‖U i-b‖^2 = ∫ ξ, ‖err i ξ‖^2 ∂μ := by
    rw [sq_norm]; exact integral_congr_ae (((repr i).fun_comp norm).fun_comp (fun r : ℝ => r^2))
  have cv := tendsto_integral_filter_of_dominated_convergence (μ:=μ)
    (F:=fun i ξ => ‖err i ξ‖^2) (f:=fun _ => 0) bound
    (.of_forall fun i => (sm i).norm.pow 2) (dom.mono fun i h => h.mono fun ξ hb => by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hb) hbound
    (.of_forall fun ξ => by simpa using ((lim ξ).norm.pow 2))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp cv
  simpa only [integral_zero,Real.sqrt_zero,←he,Real.sqrt_sq (norm_nonneg _),Function.comp_def] using hs

private theorem phase_measurable (k : Ω → ℂ) (hk : Measurable k) (h : ℝ) :
    Measurable (fun ξ => phase (k ξ) h) := Complex.continuous_exp.measurable.comp (measurable_const.mul hk)

private theorem orbit_mem (k : Ω → ℂ) (hk : Measurable k) (ki : ∀ ξ, (k ξ).re=0)
    (v : Ω → Velocity d) (hv : MemLp v 2 μ) (h : ℝ) :
    MemLp (fun ξ => phase (k ξ) h • v ξ) 2 μ := by
  apply hv.norm.mono' ((phase_measurable k hk h).aestronglyMeasurable.smul hv.1)
  exact .of_forall fun ξ => by
    change ‖phase (k ξ) h • v ξ‖ ≤ ‖v ξ‖
    rw [norm_smul,phase_norm (ki ξ),one_mul]

private def orbit (k : Ω → ℂ) (hk : Measurable k) (ki : ∀ ξ, (k ξ).re=0)
    (v : Ω → Velocity d) (hv : MemLp v 2 μ) (h : ℝ) : Lp (Velocity d) 2 μ :=
  (orbit_mem k hk ki v hv h).toLp _

private theorem orbit_ae (k : Ω → ℂ) (hk : Measurable k) (ki : ∀ ξ, (k ξ).re=0)
    (v : Ω → Velocity d) (hv : MemLp v 2 μ) (h : ℝ) :
    ⇑(orbit k hk ki v hv h) =ᵐ[μ] fun ξ => phase (k ξ) h • v ξ := (orbit_mem k hk ki v hv h).coeFn_toLp

private theorem orbitContinuous (k : Ω → ℂ) (hk : Measurable k) (ki : ∀ ξ, (k ξ).re=0)
    (v : Ω → Velocity d) (hv : MemLp v 2 μ) : Continuous (orbit k hk ki v hv) := by
  apply continuous_iff_continuousAt.mpr
  intro h
  let A := orbit k hk ki v hv
  let e (y : ℝ) (ξ : Ω) := phase (k ξ) y • v ξ - phase (k ξ) h • v ξ
  apply strongLimit (𝓝 h) A (A h) e _ (fun ξ => 4*‖v ξ‖^2)
  · exact (hv.integrable_norm_pow (p:=2) (by decide)).const_mul 4
  · apply Eventually.of_forall
    intro y
    apply Eventually.of_forall
    intro ξ
    have H := norm_sub_le (phase (k ξ) y • v ξ) (phase (k ξ) h • v ξ)
    simp only [norm_smul,phase_norm (ki ξ),one_mul] at H
    exact (pow_le_pow_left₀ (norm_nonneg _) H 2).trans_eq (by ring)
  · intro ξ
    have hh := ((phase_deriv (k ξ) h).continuousAt.smul (continuousAt_const (y:=v ξ))).tendsto
    simpa [e] using hh.sub (tendsto_const_nhds (x := phase (k ξ) h • v ξ))
  · intro y
    exact (Lp.coeFn_sub _ _).trans ((orbit_ae k hk ki v hv y).sub (orbit_ae k hk ki v hv h))

private theorem orbitDeriv (k : Ω → ℂ) (hk : Measurable k) (ki : ∀ ξ, (k ξ).re=0)
    (v : Ω → Velocity d) (hv : MemLp v 2 μ) (wv : MemLp (fun ξ => k ξ • v ξ) 2 μ) (h : ℝ) :
    HasDerivAt (orbit k hk ki v hv) (orbit k hk ki (fun ξ => k ξ • v ξ) wv h) h := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let A := orbit k hk ki v hv
  let D := orbit k hk ki (fun ξ => k ξ • v ξ) wv
  let e (t : ℝ) (ξ : Ω) := t⁻¹ • (phase (k ξ) (h+t) • v ξ - phase (k ξ) h • v ξ) -
    phase (k ξ) h • (k ξ • v ξ)
  apply strongLimit (𝓝[≠] 0) (fun t : ℝ => t⁻¹ • (A (h+t)-A h)) (D h) e _
    (fun ξ => 4*‖k ξ • v ξ‖^2)
  · exact (wv.integrable_norm_pow (p:=2) (by decide)).const_mul 4
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    apply Eventually.of_forall
    intro ξ
    have slope : ‖t⁻¹ • (phase (k ξ) (h+t) • v ξ - phase (k ξ) h • v ξ)‖ ≤ ‖k ξ • v ξ‖ := by
      rw [←sub_smul,norm_smul,norm_smul,norm_smul,norm_inv]
      calc
        _ ≤ ‖t‖⁻¹ * ((‖k ξ‖*‖t‖)*‖v ξ‖) := by
          gcongr; exact phase_slope_bound (ki ξ) h t
        _ = _ := by field_simp
    have H := norm_sub_le (t⁻¹ • (phase (k ξ) (h+t) • v ξ - phase (k ξ) h • v ξ)) (phase (k ξ) h • (k ξ • v ξ))
    have hn : ‖phase (k ξ) h • (k ξ • v ξ)‖ = ‖k ξ • v ξ‖ := by
      rw [norm_smul,phase_norm (ki ξ),one_mul]
    rw [hn] at H
    have le : ‖e t ξ‖ ≤ 2*‖k ξ • v ξ‖ := by dsimp only [e]; linarith only [slope,H]
    exact (pow_le_pow_left₀ (norm_nonneg _) le 2).trans_eq (by ring)
  · intro ξ
    have deriv := (phase_deriv (k ξ) h).smul_const (v ξ)
    rw [mul_smul] at deriv
    have lim := (hasDerivAt_iff_tendsto_slope_zero.mp deriv).sub
      (tendsto_const_nhds (x:= phase (k ξ) h • (k ξ • v ξ)))
    simpa only [e,sub_self] using lim
  · intro t
    filter_upwards [Lp.coeFn_sub (t⁻¹ • (A (h+t)-A h)) (D h), Lp.coeFn_smul t⁻¹ (A (h+t)-A h),
      Lp.coeFn_sub (A (h+t)) (A h), orbit_ae k hk ki v hv (h+t),orbit_ae k hk ki v hv h,
      orbit_ae k hk ki _ wv h] with ξ hsub hsm hdx h₁ h₀ hder
    rw [hsub]
    change (t⁻¹ • (A (h+t)-A h)) ξ - D h ξ = _
    rw [hsm]
    change t⁻¹ • ((A (h+t)-A h) ξ) - D h ξ = _
    rw [hdx]
    change t⁻¹ • (A (h+t) ξ-A h ξ) - D h ξ = _
    dsimp only [A,D,e] at *
    rw [h₁,h₀,hder]

private theorem orbitOrder (k : Ω → ℂ) (hk : Measurable k) (ki : ∀ ξ, (k ξ).re=0)
    (m : ℕ) (v : Ω → Velocity d) (hv : MemLp v 2 μ)
    (mom : ∀ j ≤ m, MemLp (fun ξ => (k ξ)^j • v ξ) 2 μ) :
    ContDiff ℝ m (orbit k hk ki v hv) := by
  induction m generalizing v with
  | zero => exact contDiff_zero.mpr (orbitContinuous k hk ki v hv)
  | succ m ih =>
    have wv : MemLp (fun ξ => k ξ • v ξ) 2 μ := by
      simpa only [pow_one] using mom 1 (by omega)
    have hd := orbitDeriv k hk ki v hv wv
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun h => (hd h).differentiableAt, by simp, ?_⟩
    rw [show deriv (orbit k hk ki v hv) = orbit k hk ki (fun ξ => k ξ • v ξ) wv from
      funext fun h => (hd h).deriv]
    apply ih
    intro j hj
    simpa only [pow_succ,mul_smul] using mom (j+1) (by omega)

/-- A finite frequency moment implies differentiability through the same order of the
actual Fourier translation orbit, in the strong L² norm. -/
theorem contDiff_of_moment (U : ℝ → Lp (Velocity d) 2 μ) (k : Ω → ℂ)
    (hk : Measurable k) (ki : ∀ ξ, (k ξ).re=0) (v : Ω → Velocity d) (hv : MemLp v 2 μ)
    (m : ℕ) (mom : MemLp (fun ξ => (k ξ)^m • v ξ) 2 μ)
    (repr : ∀ h : ℝ, ⇑(U h) =ᵐ[μ] fun ξ => Complex.exp ((h : ℂ)*k ξ) • v ξ) :
    ContDiff ℝ m U := by
  have eqU : U = orbit k hk ki v hv := funext fun h =>
    Lp.ext ((repr h).trans (orbit_ae k hk ki v hv h).symm)
  rw [eqU]
  apply orbitOrder
  intro j hj
  apply (hv.norm.add mom.norm).mono' ((hk.pow_const j).aestronglyMeasurable.smul hv.1)
  apply Eventually.of_forall
  intro ξ
  change ‖(k ξ)^j • v ξ‖ ≤ ‖v ξ‖ + ‖(k ξ)^m • v ξ‖
  simp only [norm_smul,norm_pow]
  by_cases small : ‖k ξ‖ ≤ 1
  · have hj1 := pow_le_one₀ (norm_nonneg (k ξ)) small (n:=j)
    nlinarith [mul_nonneg (pow_nonneg (norm_nonneg (k ξ)) m) (norm_nonneg (v ξ)),
      mul_le_mul_of_nonneg_right hj1 (norm_nonneg (v ξ))]
  · have hpow := pow_le_pow_right₀ (le_of_not_ge small) hj
    linarith [mul_le_mul_of_nonneg_right hpow (norm_nonneg (v ξ)),norm_nonneg (v ξ)]


/-- Real translations act on the solenoidal Fourier chart by a unitary phase.
Oddness of the frequency under reflection preserves the real-field constraint. -/
def translate (M : Model d Ω) (q : Ω → ℝ) (hq : Measurable q)
    (odd : ∀ ξ, q (M.reflect ξ) = -q ξ) (u : solenoidal M) (h : ℝ) : solenoidal M := by
  let k := fun ξ => (q ξ : ℂ)*Complex.I
  have hk : Measurable k := (Complex.measurable_ofReal.comp hq).mul_const _
  have ki : ∀ ξ, (k ξ).re=0 := by simp [k]
  let a := orbit k hk ki (fun ξ => u.val ξ) (Lp.memLp u.val) h
  refine ⟨a, ?_⟩
  have he := orbit_ae k hk ki (fun ξ => u.val ξ) (Lp.memLp u.val) h
  change admissible M a
  unfold admissible
  filter_upwards [he,M.reflect_ae he,u.property] with ξ hval href hadm
  have hp : phase (k (M.reflect ξ)) h = conj (phase (k ξ) h) := by
    simp [phase,k,odd,← Complex.exp_conj]
  change (∀ i, a (M.reflect ξ) i = conj (a ξ i)) ∧ ∑ i, (M.coord ξ i : ℂ)*a ξ i = 0
  change a ξ = _ at hval
  change a (M.reflect ξ) = _ at href
  rw [hval,href]
  constructor
  · intro i
    simp only [PiLp.smul_apply,smul_eq_mul,map_mul,hp,hadm.1 i]
  · simp only [PiLp.smul_apply,smul_eq_mul]
    simp_rw [mul_left_comm (↑(M.coord ξ _) : ℂ),← Finset.mul_sum,hadm.2,mul_zero]

theorem translate_ae (M : Model d Ω) (q : Ω → ℝ) (hq : Measurable q)
    (odd : ∀ ξ, q (M.reflect ξ) = -q ξ) (u : solenoidal M) (h : ℝ) :
    ⇑(translate M q hq odd u h).val =ᵐ[M.μ]
      fun ξ => Complex.exp ((h : ℂ)*((q ξ : ℂ)*Complex.I)) • u.val ξ :=
  orbit_ae (fun ξ => (q ξ : ℂ)*Complex.I) ((Complex.measurable_ofReal.comp hq).mul_const _)
    (by simp) _ (Lp.memLp u.val) h

/-- A real coordinate frequency moment controls spatial translation directly in the
physical solenoidal trace space. -/
theorem translate_contDiff (M : Model d Ω) (q : Ω → ℝ) (hq : Measurable q)
    (odd : ∀ ξ, q (M.reflect ξ) = -q ξ) (u : solenoidal M) (m : ℕ)
    (moment : MemLp (fun ξ => q ξ ^ m • u.val ξ) 2 M.μ) :
    ContDiff ℝ m (translate M q hq odd u) := by
  let U := translate M q hq odd u
  let k := fun ξ => (q ξ : ℂ)*Complex.I
  have hk : Measurable k := (Complex.measurable_ofReal.comp hq).mul_const _
  have ki : ∀ ξ, (k ξ).re=0 := by simp [k]
  have mh : MemLp (fun ξ => (k ξ)^m • u.val ξ) 2 M.μ := by
    apply moment.norm.mono' ((hk.pow_const m).aestronglyMeasurable.smul (Lp.memLp u.val).1)
    exact .of_forall fun ξ => by
      change ‖(k ξ)^m • u.val ξ‖ ≤ ‖q ξ ^ m • u.val ξ‖
      simp [k,norm_smul,norm_pow]
  have hd := contDiff_of_moment (fun h => (U h).val) k hk ki (fun ξ => u.val ξ)
    (Lp.memLp u.val) m mh (translate_ae M q hq odd u)
  have hc := (solenoidal M).orthogonalProjectionOnto.contDiff.comp hd
  convert hc using 1
  funext h
  exact ((solenoidal M).orthogonalProjectionOnto_mem_subspace_eq_self (U h)).symm

#print axioms contDiff_of_moment
#print axioms translate_contDiff

end
end AttackOnStokes.Bridges.GraphPhaseRegularity
