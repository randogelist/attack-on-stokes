import Spine.Bridges.StokesGap
import Spine.Bridges.StokesEvaluation
import Spine.Bridges.StokesSpectrum
import Spine.Bridges.M4_1T
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

namespace AttackOnStokes.Bridges.PeriodicGraph

open MeasureTheory Set Filter FourierTrace
open scoped ENNReal Interval Topology InnerProductSpace

noncomputable section

set_option maxHeartbeats 1000000

/-- Scalar decay acts on a vector-valued absolutely continuous mode. -/
theorem duhamel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T rate : ℝ} (hT : 0 ≤ T) {y f : ℝ → E} (hy : AbsolutelyContinuousOnInterval y 0 T)
    (hf : IntervalIntegrable f volume 0 T)
    (hd : ∀ᵐ r, r ∈ Icc 0 T → HasDerivAt y (f r-rate • y r) r) :
    y T = Real.exp (-rate*T) • y 0 + ∫ r in 0..T, Real.exp (-rate*(T-r)) • f r := by
  let e (r : ℝ) := Real.exp (rate*r)
  have he : ContDiff ℝ 1 e := by dsimp [e]; fun_prop
  have ac := StokesBand.ac_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) he.contDiffOn.absolutelyContinuousOnInterval hy
  have hI := hf.continuousOn_smul he.continuous.continuousOn
  have d : ∀ᵐ r, r ∈ Icc 0 T → HasDerivAt (fun r => e r • y r) (e r • f r) r := by
    filter_upwards [hd] with r hdr hr
    have dE : HasDerivAt e (rate*e r) r := by simpa [e,mul_comm] using ((hasDerivAt_id r).const_mul rate).exp
    apply (dE.smul (hdr hr)).congr_deriv
    rw [smul_sub,smul_smul,mul_comm rate (e r)]; abel
  have h := WeakTime.integral_of_ac hT ac hI d
  change (∫ r in 0..T, e r • f r) = e T • y T - e 0 • y 0 at h
  have hi : e T • y T = (∫ r in 0..T, e r • f r) + e 0 • y 0 := by rw [h]; abel
  have hh := congrArg (fun z : E => Real.exp (-rate*T) • z) hi
  have cancel : Real.exp (-rate*T) * e T = 1 := by dsimp only [e]; rw [← Real.exp_add]; ring_nf; simp
  rw [smul_smul,cancel,one_smul,smul_add,← intervalIntegral.integral_smul] at hh
  simp only [e,mul_zero,Real.exp_zero,one_smul] at hh
  rw [hh,add_comm]
  congr 1; apply intervalIntegral.integral_congr
  intro r _; dsimp only; rw [smul_smul,← Real.exp_add]; congr 2; ring


variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem interval_mem {K : Type*} [NormedAddCommGroup K] {T : ℝ} (hT : 0 ≤ T) {p : ℝ → K}
    (hp : MemLp p 2 (volume.restrict (Icc 0 T))) : IntervalIntegrable p volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hp.integrable (by norm_num))

theorem trace_mode (R : SpectralTrace.Scale V) (D : V →L[ℝ] V) (L : V →L[ℝ] E)
    {m ell : ℝ} (hm : 0 < m) (hJ : ∀ x, L (R.embed x) = m⁻¹ • L x)
    (hD : ∀ x, L (D x) = (ell*(m⁻¹*m⁻¹)) • L x) {T ν : ℝ} (hT : 0 < T)
    (x : StokesGraph.trajectories R.embed T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    L (StokesEvaluation.trace R hT x t) =
      Real.exp (-(ν*ell)*t) • L x.1.1 + ∫ r in 0..t, (m*Real.exp (-(ν*ell)*(t-r))) • L ((StokesGraph.coordinates R.embed D ν x).2 r) := by
  let f := (StokesGraph.coordinates R.embed D ν x).2
  let vp (r : ℝ) := L (x.1.2.2 r)
  let fp (r : ℝ) := L (f r)
  let c := L (R.embed x.1.1)
  let y (r : ℝ) := c + ∫ q in 0..r, vp q
  have hi : IntervalIntegrable vp volume 0 T := interval_mem hT.le (L.comp_memLp x.1.2.2)
  have hif : IntervalIntegrable fp volume 0 T := interval_mem hT.le (L.comp_memLp f)
  have hv := interval_mem hT.le (Lp.memLp x.1.2.2)
  have eq (r : ℝ) (hr : r ∈ Icc 0 T) : m⁻¹ • L (StokesEvaluation.trace R hT x r) = y r := by
    have hh := congrArg L (StokesEvaluation.trace_primitive R hT x r hr)
    rw [hJ,map_add,← ContinuousLinearMap.intervalIntegral_comp_comm L
      (hv.mono_set' (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le hT.le).symm ▸ hr))))] at hh
    exact hh
  have ac : AbsolutelyContinuousOnInterval y 0 T :=
    (contDiffOn_const (n:=1)).absolutelyContinuousOnInterval.fun_add (StokesBand.ac_integral hi)
  have dydt : ∀ᵐ r, r ∈ Icc 0 T → HasDerivAt y (fp r-(ν*ell) • y r) r := by
    filter_upwards [hi.ae_hasDerivAt_integral,ae_imp_of_ae_restrict (StokesGraph.coordinates_force_ae R.embed D ν x),
      ae_imp_of_ae_restrict (StokesEvaluation.trace_ae R hT x)] with r hi hg he hr
    apply ((hi ((uIcc_of_le hT.le).symm ▸ hr) 0 left_mem_uIcc).const_add c).congr_deriv
    change L (x.1.2.2 r) = L ((StokesGraph.coordinates R.embed D ν x).2 r) - (ν*ell) • y r
    rw [← eq r hr,he hr,hJ,hg hr,map_add,map_smul,hD]
    simp only [smul_smul,mul_assoc,add_sub_cancel_right]
  have hs : uIcc 0 t ⊆ uIcc 0 T := uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le hT.le).symm ▸ ht)
  have hk := duhamel ht.1 (ac.mono hs) (hif.mono_set' (uIoc_subset_uIoc_of_uIcc_subset_uIcc hs)) (by
    filter_upwards [dydt] with r hd hr; exact hd ⟨hr.1,hr.2.trans ht.2⟩)
  have h0 : y 0 = m⁻¹ • L x.1.1 := by simp [y,c,hJ]
  rw [← eq t ht,h0] at hk
  have H := congrArg (fun z : E => m • z) hk
  change m • (m⁻¹ • L _) = m • (_ + _) at H
  rw [smul_smul,mul_inv_cancel₀ hm.ne',one_smul,smul_add,← intervalIntegral.integral_smul] at H
  rw [H]
  congr 1
  · simp only [smul_smul]; congr 1; field_simp
  · apply intervalIntegral.integral_congr; intro r _; dsimp only [fp]; rw [smul_smul]


variable {d : ℕ} (h : Bool)

abbrev M := periodic d h
abbrev H : Type := ↥(solenoidal (M (d:=d) h))
abbrev F (T : ℝ) : Type := StokesGraph.TimeField (H (d:=d) h) T
abbrev X (T : ℝ) : Type := ↥(StokesGraph.trajectories (StokesSpectrum.J (M (d:=d) h)) T)

private theorem pointNorm (k : Lattice d) (x : H h) : ‖x.1 k‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change _ ≤ ‖x.1‖^2
  rw [← real_inner_self_eq_norm_sq x.1,L2.inner_def]
  have hi := (Lp.memLp x.1).integrable_norm_pow (p:=2) (by decide)
  have HH := setIntegral_le_integral (s:={k}) hi (.of_forall fun _ => sq_nonneg _)
  change (∫ ξ in {k}, ‖x.1 ξ‖^2 ∂Measure.count) ≤ _ at HH
  simpa [real_inner_self_eq_norm_sq] using HH

def point (k : Lattice d) : H (d:=d) h →L[ℝ] Velocity d :=
  let L : H h →ₗ[ℝ] Velocity d := {
    toFun x := x.1 k
    map_add' x y := Measure.ae_count_iff.mp (Lp.coeFn_add x.1 y.1) k
    map_smul' c x := Measure.ae_count_iff.mp (Lp.coeFn_smul c x.1) k }
  L.mkContinuous 1 (fun x => by change ‖x.1 k‖ ≤ 1*‖x‖; rw [one_mul]; exact pointNorm h k x)

private theorem read (k : Lattice d) (g : Symbol (M (d:=d) h)) (x : H h) :
    point (d:=d) h k (multiplier (M (d:=d) h) g x) = g.g k • point (d:=d) h k x :=
  Measure.ae_count_iff.mp (multiplier_ae (M (d:=d) h) g x) k

private theorem wave_eq (k : Lattice d) : StokesSpectrum.wave (M (d:=d) h) (!h) k = latticeEigen k := by
  cases h
  · change 1 + latticeEigen k - 1 = _; ring
  · change 0 + latticeEigen k - 0 = _; ring

/-- At every retained lattice mode the native trace solves the retarded
Stokes formula, with the physical multiplier 4π²|k|². -/
theorem mode_formula {T ν : ℝ} (hT : 0 < T) (x : X (d:=d) h T) (k : Lattice d) (t : ℝ) (ht : t ∈ Icc 0 T) :
    point (d:=d) h k (StokesEvaluation.trace (scale (M (d:=d) h)) hT x t) =
      Real.exp (-(ν*latticeEigen k)*t) • point (d:=d) h k x.1.1 +
      ∫ r in 0..t, (Real.sqrt ((M (d:=d) h).m k)*Real.exp (-(ν*latticeEigen k)*(t-r))) •
        point (d:=d) h k ((StokesGraph.coordinates (StokesSpectrum.J (M (d:=d) h)) (StokesSpectrum.D (M (d:=d) h) (!h)) ν x).2 r) := by
  apply trace_mode (scale (M (d:=d) h)) (StokesSpectrum.D (M (d:=d) h) (!h)) (point h k)
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le ((M (d:=d) h).one_le k))) ?_ ?_ hT x t ht
  · intro y; exact read h k (lower (M (d:=d) h)) y
  · intro y
    rw [read h k (StokesSpectrum.viscous _ _) y]
    dsimp only [StokesSpectrum.viscous]; rw [wave_eq,← mul_inv,Real.mul_self_sqrt (zero_le_one.trans ((M (d:=d) h).one_le k)),div_eq_mul_inv]


/-- The gap constant is exactly one in the homogeneous graph and takes
the unit-period factor in the inhomogeneous graph. -/
def gapFactor (homogeneous : Bool) : ℝ := if homogeneous then 1 else 1 + (4*Real.pi^2)⁻¹

private theorem factor_pos : 0 ≤ gapFactor h := by cases h <;> simp [gapFactor] <;> positivity

private theorem lattice_weight_bounds (k : Lattice d) :
    latticeEigen k ≤ (M h).m k ∧ (M h).m k ≤ gapFactor h * latticeEigen k := by
  have hex : ∃ i, k.1 i ≠ 0 := by by_contra! h; exact k.2 (funext h)
  obtain ⟨i,hi⟩ := hex
  have hi' : (1:ℤ) ≤ k.1 i ^ 2 := by have := sq_pos_of_ne_zero hi; omega
  have hsq : (1:ℝ) ≤ (k.1 i : ℝ)^2 := by exact_mod_cast hi'
  have hg := Finset.single_le_sum (f:=fun a : Fin d => (k.1 a : ℝ)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have he : 4*Real.pi^2 ≤ latticeEigen k := by
    unfold latticeEigen; exact le_mul_of_one_le_right (by positivity) (hsq.trans hg)
  have hpi : 0 < 4*Real.pi^2 := by positivity
  cases h
  · change latticeEigen k ≤ 1 + latticeEigen k ∧ 1 + latticeEigen k ≤ (1+(4*Real.pi^2)⁻¹)*latticeEigen k
    constructor
    · linarith
    · rw [add_mul,one_mul,inv_mul_eq_div]; linarith [(one_le_div hpi).mpr he]
  · change latticeEigen k ≤ 0 + latticeEigen k ∧ 0 + latticeEigen k ≤ 1*latticeEigen k
    simp

private theorem norm_integral (x : H (d:=d) h) : ‖x‖^2 = ∫ k, ‖point h k x‖^2 ∂Measure.count := by
  change ‖x.1‖^2 = _
  rw [← real_inner_self_eq_norm_sq x.1,L2.inner_def]
  apply integral_congr_ae; exact .of_forall fun _ => real_inner_self_eq_norm_sq _

private theorem K_integral (n : ℕ) (x : H (d:=d) h) :
    let m := M (d:=d) h
    let z := StokesSpectrum.P m n (StokesSpectrum.J m x)
    ⟪z,StokesSpectrum.A m (!h) n z⟫_ℝ = ∫ k, (if m.m k ≤ n then latticeEigen k / m.m k else 0)*‖point h k x‖^2 ∂Measure.count := by
  let m := M (d:=d) h
  let z := StokesSpectrum.P m n (StokesSpectrum.J m x)
  change ⟪z.1,(StokesSpectrum.A m (!h) n z).1⟫_ℝ = _
  rw [L2.inner_def]; apply integral_congr_ae; filter_upwards with k
  change ⟪point h k z,point h k (StokesSpectrum.A m (!h) n z)⟫_ℝ = _
  rw [read h k (StokesSpectrum.generator m (!h) n) z,real_inner_smul_right,real_inner_self_eq_norm_sq]
  change _ * ‖point h k (StokesSpectrum.P m n (StokesSpectrum.J m x))‖^2 = _
  rw [read h k (cut m n) _,read h k (lower m) _]
  have hp := zero_lt_one.trans_le (m.one_le k)
  change _ = (if m.m k ≤ n then latticeEigen k / m.m k else 0)*‖point h k x‖^2
  by_cases hn : m.m k ≤ n
  · simp only [StokesSpectrum.generator,cut,lower,if_pos hn,one_smul,norm_smul,mul_pow,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      inv_pow,Real.sq_sqrt hp.le]; change StokesSpectrum.wave (M h) (!h) k * _ = _; rw [wave_eq]; ring
  · simp [StokesSpectrum.generator,cut,hn]

private theorem K_int (n : ℕ) (x : H (d:=d) h) :
    Integrable (fun k : Lattice d => (if (M h).m k ≤ n then latticeEigen k / (M h).m k else 0)*‖point h k x‖^2) Measure.count := by
  apply ((Lp.memLp x.1).integrable_norm_pow (p:=2) (by decide)).mono'
    (measurable_of_countable _).aestronglyMeasurable
  filter_upwards with k
  by_cases hn : (M h).m k ≤ n
  · have hp := zero_lt_one.trans_le ((M h).one_le k)
    have hpos : 0 ≤ latticeEigen k := by unfold latticeEigen; positivity
    simp only [if_pos hn,norm_mul,Real.norm_of_nonneg (div_nonneg hpos hp.le),Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (sq_nonneg _) ((div_le_one hp).mpr (lattice_weight_bounds h k).1)
  · simp [hn]

theorem gap : StokesGap.Bounds (StokesSpectrum.spectrum (M (d:=d) h) (!h)) (gapFactor h) := by
  let m := M (d:=d) h
  let C := gapFactor h
  have Cpos : 0 ≤ C := factor_pos h
  refine ⟨Cpos,?_,?_,?_⟩
  · intro n u
    change ‖StokesSpectrum.P m n u‖^2 ≤ C * ⟪StokesSpectrum.P m n (StokesSpectrum.J m u),StokesSpectrum.A m (!h) n (StokesSpectrum.P m n (StokesSpectrum.J m u))⟫_ℝ
    rw [norm_integral h, K_integral h,← integral_const_mul]
    apply integral_mono ((Lp.memLp (StokesSpectrum.P m n u).1).integrable_norm_pow (p:=2) (by decide))
      ((K_int h n u).const_mul C)
    intro k
    change ‖point h k (StokesSpectrum.P m n u)‖^2 ≤ C * ((if m.m k ≤ n then latticeEigen k/m.m k else 0)*‖point h k u‖^2)
    rw [read h k (cut m n) _]
    by_cases hn : m.m k ≤ n
    · simp only [cut,if_pos hn,one_smul]
      have hp := zero_lt_one.trans_le (m.one_le k)
      have hscalar : 1 ≤ C * (latticeEigen k / m.m k) := by rw [← mul_div_assoc]; exact (one_le_div hp).mpr (lattice_weight_bounds h k).2
      nlinarith only [mul_le_mul_of_nonneg_right hscalar (sq_nonneg ‖point h k u‖)]
    · simp only [cut,if_neg hn,zero_smul,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,mul_zero,le_refl]
  · intro n a
    change ⟪StokesSpectrum.P m n (StokesSpectrum.J m a),StokesSpectrum.A m (!h) n (StokesSpectrum.P m n (StokesSpectrum.J m a))⟫_ℝ ≤ ‖a‖^2
    rw [K_integral h,norm_integral h]
    apply integral_mono (K_int h n a) ((Lp.memLp a.1).integrable_norm_pow (p:=2) (by decide))
    intro k
    change (if m.m k ≤ n then latticeEigen k/m.m k else 0)*‖point h k a‖^2 ≤ ‖point h k a‖^2
    by_cases hn : m.m k ≤ n
    · rw [if_pos hn]; exact mul_le_of_le_one_left (sq_nonneg _) ((div_le_one (zero_lt_one.trans_le (m.one_le k))).mpr (lattice_weight_bounds h k).1)
    · simp [hn]
  · intro n u
    change ‖StokesSpectrum.P m n u‖^2 ≤ C^2 * ‖StokesSpectrum.A m (!h) n (StokesSpectrum.P m n (StokesSpectrum.J m (StokesSpectrum.J m u)))‖^2
    rw [StokesSpectrum.genProjected,norm_integral h,norm_integral h,← integral_const_mul]
    apply integral_mono ((Lp.memLp (StokesSpectrum.P m n u).1).integrable_norm_pow (p:=2) (by decide))
      (((Lp.memLp (StokesSpectrum.P m n (StokesSpectrum.D m (!h) u)).1).integrable_norm_pow (p:=2) (by decide)).const_mul (C^2))
    intro k
    change ‖point h k (StokesSpectrum.P m n u)‖^2 ≤ C^2*‖point h k (StokesSpectrum.P m n (StokesSpectrum.D m (!h) u))‖^2
    rw [read h k (cut m n) _,read h k (cut m n) _,read h k (StokesSpectrum.viscous m (!h)) _]
    by_cases hn : m.m k ≤ n
    · have hpos : 0 ≤ latticeEigen k := by unfold latticeEigen; positivity
      have hp := zero_lt_one.trans_le (m.one_le k)
      have hscalar : 1 ≤ C * (latticeEigen k/m.m k) := by rw [← mul_div_assoc]; exact (one_le_div hp).mpr (lattice_weight_bounds h k).2
      have hw : StokesSpectrum.wave m (!h) k = latticeEigen k := wave_eq h k
      simp only [cut,StokesSpectrum.viscous,if_pos hn,one_smul,norm_smul,mul_pow,hw,Real.norm_of_nonneg (div_nonneg hpos hp.le)]
      have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hscalar 2) (sq_nonneg ‖point h k u‖)
      nlinarith only [hh]
    · simp [cut,hn]


#print axioms mode_formula
end
end AttackOnStokes.Bridges.PeriodicGraph
