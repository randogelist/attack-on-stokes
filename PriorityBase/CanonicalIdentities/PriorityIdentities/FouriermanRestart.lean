import PriorityIdentities.FouriermanHeat
import PriorityIdentities.FouriermanWholeSpace
import PriorityIdentities.FouriermanLattice
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Spine.M02.Picard

namespace Mejor.Fourierman
open MeasureTheory
open scoped InnerProductSpace Topology

section FourierL1

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {d : ℕ}

local notation "Vec" n => EuclideanSpace ℂ (Fin n)

private noncomputable def fouriermanHeatSymbol (b : ℝ) (w : (Vec d)) : (Vec d) →L[ℂ] (Vec d) →L[ℂ] (Vec d) :=
  Real.exp (-b * ‖w‖ ^ 2) • ((Complex.I • innerSL ℂ w).smulRight (ℂ ∙ w)ᗮ.starProjection)

variable (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant]
    [MeasurableSpace (Vec d)] [BorelSpace (Vec d)] (wave : G → (Vec d)) (hw : Measurable wave)

omit [MeasurableSpace (Vec d)] [BorelSpace (Vec d)] in
private theorem fourierman_heat_slice_integrable (b : ℝ) (f g : Lp (Vec d) 1 μ) :
    ∀ᵐ x ∂μ, ConvolutionExistsAt (f : G → (Vec d)) g x (fouriermanHeatSymbol b (wave x)) μ := by
  filter_upwards [(L1.integrable_coeFn f).norm.ae_convolution_exists
    (ContinuousLinearMap.mul ℝ ℝ) (L1.integrable_coeFn g).norm] with x hx
  exact hx.of_norm _ (Lp.memLp f).1 (Lp.memLp g).1

private noncomputable def fouriermanHeatL1Value (b : ℝ) (hb : 0 < b) (f g : Lp (Vec d) 1 μ) : Lp (Vec d) 1 μ :=
  (fourierman_projected_heat_convolution_L1 μ wave f g hw (Lp.stronglyMeasurable f).measurable
    (Lp.stronglyMeasurable g).measurable (L1.integrable_coeFn f) (L1.integrable_coeFn g) hb).1.toL1 _

private theorem fouriermanHeatL1Value_ae (b : ℝ) (hb : 0 < b) (f g : Lp (Vec d) 1 μ) :
    (fouriermanHeatL1Value μ wave hw b hb f g : G → (Vec d)) =ᵐ[μ]
      fun x => convolution (f : G → (Vec d)) g (fouriermanHeatSymbol b (wave x)) μ x := by
  exact (fourierman_projected_heat_convolution_L1 μ wave f g hw (Lp.stronglyMeasurable f).measurable
    (Lp.stronglyMeasurable g).measurable (L1.integrable_coeFn f) (L1.integrable_coeFn g) hb).1.coeFn_toL1

/-- Bounded bilinear Fourier convection on actual L¹ equivalence classes
at positive heat lag, with the physical Leray projection. -/
noncomputable def fouriermanHeatL1Bilinear (b : ℝ) (hb : 0 < b) :
    Lp (Vec d) 1 μ →L[ℂ] Lp (Vec d) 1 μ →L[ℂ] Lp (Vec d) 1 μ := by
  let A := fouriermanHeatL1Value μ wave hw b hb
  let P (x : G) := fouriermanHeatSymbol b (wave x)
  have he := fouriermanHeatL1Value_ae μ wave hw b hb
  have hi := fourierman_heat_slice_integrable μ wave b
  let B : Lp (Vec d) 1 μ →ₗ[ℂ] Lp (Vec d) 1 μ →ₗ[ℂ] Lp (Vec d) 1 μ := LinearMap.mk₂ ℂ A
    (by
      intro f g v
      apply Lp.ext
      filter_upwards [he (f + g) v, Lp.coeFn_add (A f v) (A g v), he f v, he g v, hi f v, hi g v]
        with x h₁ h₂ hf hg ifv igv
      change A (f + g) v x = (A f v + A g v) x
      rw [h₁, h₂, Pi.add_apply, hf, hg, convolution_congr (P x) (Lp.coeFn_add f g) (Filter.EventuallyEq.rfl)]
      exact ifv.add_distrib igv)
    (by
      intro c f v
      apply Lp.ext
      filter_upwards [he (c • f) v, Lp.coeFn_smul c (A f v), he f v] with x h₁ h₂ hv
      change A (c • f) v x = (c • A f v) x
      rw [h₁, h₂, Pi.smul_apply, hv, convolution_congr (P x) (Lp.coeFn_smul c f) (Filter.EventuallyEq.rfl), smul_convolution]
      rfl)
    (by
      intro v f g
      apply Lp.ext
      filter_upwards [he v (f + g), Lp.coeFn_add (A v f) (A v g), he v f, he v g, hi v f, hi v g]
        with x h₁ h₂ hf hg ivf ivg
      change A v (f + g) x = (A v f + A v g) x
      rw [h₁, h₂, Pi.add_apply, hf, hg, convolution_congr (P x) (Filter.EventuallyEq.rfl) (Lp.coeFn_add f g)]
      exact ivf.distrib_add ivg)
    (by
      intro c v f
      apply Lp.ext
      filter_upwards [he v (c • f), Lp.coeFn_smul c (A v f), he v f] with x h₁ h₂ hf
      change A v (c • f) x = (c • A v f) x
      rw [h₁, h₂, Pi.smul_apply, hf, convolution_congr (P x) (Filter.EventuallyEq.rfl) (Lp.coeFn_smul c f), convolution_smul]
      rfl)
  apply B.mkContinuous₂ (Real.sqrt b)⁻¹
  intro f g
  change ‖fouriermanHeatL1Value μ wave hw b hb f g‖ ≤ _
  unfold fouriermanHeatL1Value
  rw [L1.norm_of_fun_eq_integral_norm, L1.norm_eq_integral_norm f, L1.norm_eq_integral_norm g, mul_assoc]
  exact (fourierman_projected_heat_convolution_L1 μ wave f g hw (Lp.stronglyMeasurable f).measurable
    (Lp.stronglyMeasurable g).measurable (L1.integrable_coeFn f) (L1.integrable_coeFn g) hb).2


theorem fourierman_heatL1Bilinear_ae (b : ℝ) (hb : 0 < b) (f g : Lp (Vec d) 1 μ) :
    (fouriermanHeatL1Bilinear μ wave hw b hb f g : G → Vec d) =ᵐ[μ]
      fouriermanProjectedHeatConvolution μ wave b f g :=
  fouriermanHeatL1Value_ae μ wave hw b hb f g

theorem fourierman_heatL1Bilinear_norm_le (b : ℝ) (hb : 0 < b) :
    ‖fouriermanHeatL1Bilinear μ wave hw b hb‖ ≤ (Real.sqrt b)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro g
  have he := fourierman_heatL1Bilinear_ae μ wave hw b hb f g
  have hn := integral_congr_ae (he.fun_comp norm)
  simp only [Function.comp_def] at hn
  rw [L1.norm_eq_integral_norm, hn, L1.norm_eq_integral_norm f, L1.norm_eq_integral_norm g, mul_assoc]
  exact (fourierman_projected_heat_convolution_L1 μ wave f g hw (Lp.stronglyMeasurable f).measurable
    (Lp.stronglyMeasurable g).measurable (L1.integrable_coeFn f) (L1.integrable_coeFn g) hb).2


omit [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ] [μ.IsAddRightInvariant] [MeasurableSpace (Vec d)] [BorelSpace (Vec d)] in
private theorem fourierman_projected_heat_split (a b : ℝ) (f g : G → Vec d) (x : G) :
    fouriermanProjectedHeatConvolution μ wave b f g x =
      Real.exp (-((b - a) * ‖wave x‖ ^ 2)) • fouriermanProjectedHeatConvolution μ wave a f g x := by
  unfold fouriermanProjectedHeatConvolution
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_smul, ← Real.exp_add]
  congr 2
  ring

theorem fourierman_heatL1Bilinear_lipschitz {a s t : ℝ} (ha : 0 < a) (hs : 2 * a ≤ s) (ht : 2 * a ≤ t) :
    ‖fouriermanHeatL1Bilinear μ wave hw s (by linarith) - fouriermanHeatL1Bilinear μ wave hw t (by linarith)‖ ≤
      |s - t| * a⁻¹ * (Real.sqrt a)⁻¹ := by
  let c := |s - t| * a⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro g
  let S := fouriermanHeatL1Bilinear μ wave hw s (by linarith) f g
  let T := fouriermanHeatL1Bilinear μ wave hw t (by linarith) f g
  let A := fouriermanHeatL1Bilinear μ wave hw a ha f g
  have hnorm : ‖S - T‖ ≤ ‖c • A‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub S T, Lp.coeFn_smul c A,
      fourierman_heatL1Bilinear_ae μ wave hw s (by linarith) f g,
      fourierman_heatL1Bilinear_ae μ wave hw t (by linarith) f g,
      fourierman_heatL1Bilinear_ae μ wave hw a ha f g] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, Pi.sub_apply, Pi.smul_apply]
    change ‖S x - T x‖ ≤ ‖c • A x‖
    rw [h₃, h₄, h₅, fourierman_projected_heat_split μ wave a s _ _ x,
      fourierman_projected_heat_split μ wave a t _ _ x, ← sub_smul, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_of_nonneg hc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have h := wholeSpaceThree_heat_symbol_lipschitz (a := a) (s := s - a) (t := t - a)
      ha (by linarith) (by linarith) ‖wave x‖
    simpa only [sub_sub_sub_cancel_right] using h
  change ‖S - T‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hc] at hnorm
  refine hnorm.trans ?_
  have hA := (fouriermanHeatL1Bilinear μ wave hw a ha).le_opNorm₂ f g
  have hop := fourierman_heatL1Bilinear_norm_le μ wave hw a ha
  calc
    c * ‖A‖ ≤ c * (((Real.sqrt a)⁻¹ * ‖f‖) * ‖g‖) := by
      apply mul_le_mul_of_nonneg_left _ hc
      exact hA.trans (by gcongr)
    _ = _ := by dsimp only [c]; ring

theorem fourierman_heatL1Bilinear_continuous :
    Continuous (fun t : Set.Ioi (0 : ℝ) => fouriermanHeatL1Bilinear μ wave hw t.1 t.2) := by
  refine (Metric.continuous_iff (f := fun t : Set.Ioi (0 : ℝ) => fouriermanHeatL1Bilinear μ wave hw t.1 t.2)).2 ?_
  intro t ε hε
  have htpos : 0 < t.val := t.property
  let a := t.val / 4
  have ha : 0 < a := by dsimp [a]; positivity
  let K := a⁻¹ * (Real.sqrt a)⁻¹
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨min a (ε / (K + 1)), lt_min ha (by positivity), ?_⟩
  intro s hs
  have hd : |s.val - t.val| < min a (ε / (K + 1)) := by simpa only [Subtype.dist_eq, Real.dist_eq] using hs
  have hs' := (abs_lt.mp (hd.trans_le (min_le_left _ _))).1
  have hl := fourierman_heatL1Bilinear_lipschitz μ wave hw ha (s := s.val) (t := t.val)
    (by dsimp [a] at *; linarith) (by dsimp [a]; linarith)
  rw [dist_eq_norm (fouriermanHeatL1Bilinear μ wave hw s.val s.property) (fouriermanHeatL1Bilinear μ wave hw t.val t.property)]
  apply hl.trans_lt
  rw [mul_assoc]
  have hsmall := (lt_div_iff₀ (show 0 < K + 1 by positivity)).mp (hd.trans_le (min_le_right _ _))
  change |s.val - t.val| * K < ε
  linarith [abs_nonneg (s.val - t.val)]

end FourierL1
end Mejor.Fourierman

#print axioms Mejor.Fourierman.fouriermanHeatL1Bilinear
#print axioms Mejor.Fourierman.fourierman_heatL1Bilinear_continuous

namespace Mejor.Fourierman
open MeasureTheory
open scoped BoundedContinuousFunction Topology

/-- A path records t^(1/4) times the Fourier L¹ state on the positive restart interval. -/
abbrev FouriermanPath (h : ℝ) (E : Type*) [PseudoMetricSpace E] :=
  BoundedContinuousFunction (Set.Ioc (0 : ℝ) h) E

private abbrev UnitTimes := Set.Ioo (0 : ℝ) 1

noncomputable local instance : MeasureSpace UnitTimes := Measure.Subtype.measureSpace

private def timeFraction {h : ℝ} (t : Set.Ioc (0 : ℝ) h) (z : UnitTimes) : Set.Ioc (0 : ℝ) h :=
  ⟨t.val * z.val, mul_pos t.property.1 z.property.1,
    (mul_le_of_le_one_right t.property.1.le z.property.2.le).trans t.property.2⟩

private def lagFraction {h : ℝ} (t : Set.Ioc (0 : ℝ) h) (z : UnitTimes) : Set.Ioi (0 : ℝ) :=
  ⟨t.val * (1 - z.val), mul_pos t.property.1 (sub_pos.mpr z.property.2)⟩

private noncomputable def unitKernel (z : UnitTimes) : ℝ :=
  z.val ^ (-(1 / 2 : ℝ)) * (1 - z.val) ^ (-(1 / 2 : ℝ))

private theorem unitKernel_nonneg (z : UnitTimes) : 0 ≤ unitKernel z :=
  mul_nonneg (Real.rpow_nonneg z.property.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr z.property.2.le) _)

private theorem unitKernel_mass : Integrable unitKernel volume ∧ (∫ z, unitKernel z) = Real.pi := by
  obtain ⟨hi, he⟩ := fourierman_bilinear_time_kernel 1 zero_lt_one
  let k (r : ℝ) := r ^ (-(1 / 2 : ℝ)) * (1 - r) ^ (-(1 / 2 : ℝ))
  have hi' : IntegrableOn k (Set.Ioo 0 1) volume := by
    simpa only [k, IntegrableOn, restrict_Ioo_eq_restrict_Ioc] using
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi
  refine ⟨(integrableOn_iff_comap_subtypeVal measurableSet_Ioo).mp hi', ?_⟩
  rw [show (∫ z, unitKernel z) = ∫ r in Set.Ioo 0 1, k r from integral_subtype measurableSet_Ioo k,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  exact he

section Trajectory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    {h : ℝ}

/-- The operator H at a positive lag is the projected heat multiplied by the
square root of the viscous lag. Its normalized operator norm is at most one. -/
private noncomputable def pathIntegrand (H : Set.Ioi (0 : ℝ) → E →L[ℂ] E →L[ℂ] E)
    (F G : FouriermanPath h E) (t : Set.Ioc (0 : ℝ) h) (z : UnitTimes) : E :=
  unitKernel z • H (lagFraction t z) (F (timeFraction t z)) (G (timeFraction t z))

private theorem pathIntegrand_continuous (H : Set.Ioi (0 : ℝ) → E →L[ℂ] E →L[ℂ] E)
    (hH : Continuous H) (F G : FouriermanPath h E) :
    Continuous (fun p : Set.Ioc (0 : ℝ) h × UnitTimes => pathIntegrand H F G p.1 p.2) := by
  have ht : Continuous (fun p : Set.Ioc (0 : ℝ) h × UnitTimes => timeFraction p.1 p.2) :=
    Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)) _
  have hl : Continuous (fun p : Set.Ioc (0 : ℝ) h × UnitTimes => lagFraction p.1 p.2) :=
    Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd))) _
  have hk : Continuous unitKernel :=
    (continuous_subtype_val.rpow_const (fun z => Or.inl (ne_of_gt z.property.1))).mul
      ((continuous_const.sub continuous_subtype_val).rpow_const (fun z => Or.inl (ne_of_gt (sub_pos.mpr z.property.2))))
  exact (hk.comp continuous_snd).smul (((hH.comp hl).clm_apply (F.continuous.comp ht)).clm_apply (G.continuous.comp ht))

private theorem pathIntegrand_bound (H : Set.Ioi (0 : ℝ) → E →L[ℂ] E →L[ℂ] E)
    (hb : ∀ s, ‖H s‖ ≤ 1) (F G : FouriermanPath h E) (t : Set.Ioc (0 : ℝ) h) (z : UnitTimes) :
    ‖pathIntegrand H F G t z‖ ≤ unitKernel z * (‖F‖ * ‖G‖) := by
  rw [pathIntegrand, norm_smul, Real.norm_of_nonneg (unitKernel_nonneg z)]
  apply mul_le_mul_of_nonneg_left _ (unitKernel_nonneg z)
  refine ((H _).le_opNorm₂ _ _).trans ?_
  calc
    _ ≤ 1 * ‖F‖ * ‖G‖ := by
      exact mul_le_mul (mul_le_mul (hb _) (F.norm_coe_le_norm _) (norm_nonneg _) zero_le_one)
        (G.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
    _ = _ := by rw [one_mul]

private theorem pathIntegrand_integrable (H : Set.Ioi (0 : ℝ) → E →L[ℂ] E →L[ℂ] E)
    (hH : Continuous H) (hb : ∀ s, ‖H s‖ ≤ 1) (F G : FouriermanPath h E) (t : Set.Ioc (0 : ℝ) h) :
    Integrable (pathIntegrand H F G t) volume :=
  (unitKernel_mass.1.mul_const (‖F‖ * ‖G‖)).mono'
    ((pathIntegrand_continuous H hH F G).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall (pathIntegrand_bound H hb F G t))

private theorem pathIntegral_continuous (H : Set.Ioi (0 : ℝ) → E →L[ℂ] E →L[ℂ] E)
    (hH : Continuous H) (hb : ∀ s, ‖H s‖ ≤ 1) (F G : FouriermanPath h E) :
    Continuous (fun t => ∫ z, pathIntegrand H F G t z) := by
  have hc := pathIntegrand_continuous H hH F G
  exact continuous_of_dominated
    (fun t => ((hc.comp ((continuous_const (y := t)).prodMk continuous_id)).aestronglyMeasurable))
    (fun t => Filter.Eventually.of_forall (pathIntegrand_bound H hb F G t))
    (unitKernel_mass.1.mul_const (‖F‖ * ‖G‖))
    (Filter.Eventually.of_forall (fun z => hc.comp (continuous_id.prodMk (continuous_const (y := z)))))

private theorem pathIntegral_bound (H : Set.Ioi (0 : ℝ) → E →L[ℂ] E →L[ℂ] E)
    (hH : Continuous H) (hb : ∀ s, ‖H s‖ ≤ 1) (F G : FouriermanPath h E) (t : Set.Ioc (0 : ℝ) h) :
    ‖∫ z, pathIntegrand H F G t z‖ ≤ Real.pi * (‖F‖ * ‖G‖) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := pathIntegrand_integrable H hH hb F G t
  exact (integral_mono hi.norm (unitKernel_mass.1.mul_const _) (pathIntegrand_bound H hb F G t)).trans_eq (by
    rw [integral_mul_const, unitKernel_mass.2])


variable [IsScalarTower ℝ ℂ E] [CompleteSpace E]

private noncomputable def weightedDuhamelValue (ν : ℝ)
    (H : Set.Ioi (0 : ℝ) → E →L[ℂ] E →L[ℂ] E) (hH : Continuous H) (hb : ∀ s, ‖H s‖ ≤ 1)
    (F G : FouriermanPath h E) : FouriermanPath h E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : Set.Ioc (0 : ℝ) h => (t.val ^ (1 / 4 : ℝ) / Real.sqrt ν) • ∫ z, pathIntegrand H F G t z)
    ((((continuous_subtype_val.rpow_const (fun _ => Or.inr (by norm_num))).div_const _)).smul
      (pathIntegral_continuous H hH hb F G))
    (h ^ (1 / 4 : ℝ) / Real.sqrt ν * (Real.pi * (‖F‖ * ‖G‖))) (by
      intro t
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg t.property.1.le _) (Real.sqrt_nonneg _))]
      apply mul_le_mul _ (pathIntegral_bound H hH hb F G t) (norm_nonneg _)
        (div_nonneg (Real.rpow_nonneg (t.property.1.le.trans t.property.2) _) (Real.sqrt_nonneg _))
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow t.property.1.le t.property.2 (by norm_num)) (Real.sqrt_nonneg _))

/-- The Duhamel operator on the complete space of quarter-power weighted continuous paths.
The normalized lag kernel H is bounded by one. -/
noncomputable def fouriermanWeightedDuhamel (ν : ℝ) (hh : 0 ≤ h)
    (H : Set.Ioi (0 : ℝ) → E →L[ℂ] E →L[ℂ] E) (hH : Continuous H) (hb : ∀ s, ‖H s‖ ≤ 1) :
    FouriermanPath h E →L[ℂ] FouriermanPath h E →L[ℂ] FouriermanPath h E := by
  let A := weightedDuhamelValue (h := h) ν H hH hb
  let scale (t : Set.Ioc (0 : ℝ) h) := t.val ^ (1 / 4 : ℝ) / Real.sqrt ν
  have intg := pathIntegrand_integrable (h := h) H hH hb
  let B : FouriermanPath h E →ₗ[ℂ] FouriermanPath h E →ₗ[ℂ] FouriermanPath h E :=
    LinearMap.mk₂ ℂ A (by
      intro F G V
      ext t
      change scale t • (∫ z, pathIntegrand H (F + G) V t z) = scale t • (∫ z, pathIntegrand H F V t z) + scale t • (∫ z, pathIntegrand H G V t z)
      rw [← smul_add, ← integral_add (intg F V t) (intg G V t)]
      congr 1
      apply integral_congr_ae
      filter_upwards with z
      simp [pathIntegrand, map_add, smul_add])
    (by
      intro c F V
      ext t
      change scale t • (∫ z, pathIntegrand H (c • F) V t z) = c • (scale t • ∫ z, pathIntegrand H F V t z)
      rw [smul_comm c, ← integral_smul c]
      congr 1
      apply integral_congr_ae
      filter_upwards with z
      simp [pathIntegrand, smul_comm c])
    (by
      intro V F G
      ext t
      change scale t • (∫ z, pathIntegrand H V (F + G) t z) = scale t • (∫ z, pathIntegrand H V F t z) + scale t • (∫ z, pathIntegrand H V G t z)
      rw [← smul_add, ← integral_add (intg V F t) (intg V G t)]
      congr 1
      apply integral_congr_ae
      filter_upwards with z
      simp [pathIntegrand, map_add, smul_add])
    (by
      intro c V F
      ext t
      change scale t • (∫ z, pathIntegrand H V (c • F) t z) = c • (scale t • ∫ z, pathIntegrand H V F t z)
      rw [smul_comm c, ← integral_smul c]
      congr 1
      apply integral_congr_ae
      filter_upwards with z
      simp [pathIntegrand, smul_comm c])
  apply B.mkContinuous₂ (h ^ (1 / 4 : ℝ) / Real.sqrt ν * Real.pi)
  intro F G
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro t
  change ‖scale t • ∫ z, pathIntegrand H F G t z‖ ≤ _
  dsimp only [scale]
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg t.property.1.le _) (Real.sqrt_nonneg _))]
  refine (mul_le_mul
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow t.property.1.le t.property.2 (by norm_num)) (Real.sqrt_nonneg _))
    (pathIntegral_bound H hH hb F G t) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

omit [CompleteSpace E] in
theorem fourierman_weightedDuhamel_norm_le (ν : ℝ) (hh : 0 ≤ h)
    (H : Set.Ioi (0 : ℝ) → E →L[ℂ] E →L[ℂ] E) (hH : Continuous H) (hb : ∀ s, ‖H s‖ ≤ 1) :
    ‖fouriermanWeightedDuhamel ν hh H hH hb‖ ≤ h ^ (1 / 4 : ℝ) / Real.sqrt ν * Real.pi := by
  unfold fouriermanWeightedDuhamel
  exact LinearMap.mkContinuous₂_norm_le _ (by positivity) _

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
/-- Picard iteration of A - B(u,u) has a unique solution in the ball of
radius 2M when the product of the bilinear norm and M is at most 1/8. -/
theorem fourierman_quadratic_fixed_point (A : E) (B : E →L[ℂ] E →L[ℂ] E)
    {M : ℝ} (hA : ‖A‖ ≤ M) (hsmall : ‖B‖ * M ≤ 1 / 8) :
    ∃! u, ‖u‖ ≤ 2 * M ∧ u = A - B u u := by
  have hM : 0 ≤ M := (norm_nonneg A).trans hA
  let D := Metric.closedBall (0 : E) (2 * M)
  have memD (v : E) : v ∈ D ↔ ‖v‖ ≤ 2 * M := by simp [D, Metric.mem_closedBall]
  have maps (v : D) : A - B v.val v.val ∈ D := by
    have hv := (memD v.val).mp v.property
    apply (memD _).mpr
    refine (norm_sub_le _ _).trans ((add_le_add hA (B.le_opNorm₂ _ _)).trans ?_)
    have hb : ‖B‖ * ‖v.val‖ * ‖v.val‖ ≤ (‖B‖ * M) * (4 * M) := by
      calc
        _ ≤ ‖B‖ * (2 * M) * (2 * M) := by gcongr
        _ = _ := by ring
    nlinarith [hb, mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 4 * M by positivity)]
  let Φ (v : D) : D := ⟨A - B v.val v.val, maps v⟩
  have lip : LipschitzWith (1 / 2) Φ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hx := (memD _).mp x.property
    have hy := (memD _).mp y.property
    change dist (A - B x.val x.val) (A - B y.val y.val) ≤ _ * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm, show A - B x.val x.val - (A - B y.val y.val) =
      -(B (x.val - y.val) x.val + B y.val (x.val - y.val)) by simp [map_sub], norm_neg]
    refine (norm_add_le _ _).trans ((add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)).trans ?_)
    calc
      _ = (‖B‖ * (‖x.val‖ + ‖y.val‖)) * ‖x.val - y.val‖ := by ring
      _ ≤ ((1 / 2 : ℝ)) * ‖x.val - y.val‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add hx hy) (norm_nonneg B)]
      _ = _ := by norm_num
  let start : D := ⟨0, (memD 0).mpr (by simpa using (show 0 ≤ 2 * M by positivity))⟩
  letI : CompleteSpace D := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  obtain ⟨u, hfix, unique⟩ := AttackOnStokes.Picard.existsUnique_fixedPoint Φ start (by norm_num) lip
  refine ⟨u.val, ⟨(memD _).mp u.property, (congrArg Subtype.val hfix).symm⟩, ?_⟩
  rintro v ⟨hv, he⟩
  let w : D := ⟨v, (memD _).mpr hv⟩
  have hw : Φ w = w := Subtype.ext he.symm
  exact congrArg Subtype.val (unique w hw)

end Trajectory

section PhysicalPath

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {d : ℕ} (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant]

local notation "Vec" n => EuclideanSpace ℂ (Fin n)
variable [MeasurableSpace (Vec d)] [BorelSpace (Vec d)] (wave : G → Vec d) (hw : Measurable wave)
    {ν h : ℝ} (hν : 0 < ν)

private noncomputable def normalizedHeat (s : Set.Ioi (0 : ℝ)) :=
  (Real.sqrt (ν * s.val) : ℂ) • fouriermanHeatL1Bilinear μ wave hw (ν * s.val) (mul_pos hν s.property)

private theorem normalizedHeat_continuous : Continuous (normalizedHeat μ wave hw hν) := by
  have hc : Continuous (fun s : Set.Ioi (0 : ℝ) => (⟨ν * s.val, mul_pos hν s.property⟩ : Set.Ioi (0 : ℝ))) :=
    (continuous_const.mul continuous_subtype_val).subtype_mk _
  have hs : Continuous (fun s : Set.Ioi (0 : ℝ) => (Real.sqrt (ν * s.val) : ℂ)) :=
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    (continuous_const.mul (continuous_subtype_val : Continuous (fun s : Set.Ioi (0 : ℝ) => s.val)))))
  have hk := (fourierman_heatL1Bilinear_continuous μ wave hw).comp hc
  change Continuous (fun s : Set.Ioi (0 : ℝ) => (Real.sqrt (ν * s.val) : ℂ) •
    fouriermanHeatL1Bilinear μ wave hw (ν * s.val) (mul_pos hν s.property))
  exact hs.smul hk

private theorem normalizedHeat_bound (s : Set.Ioi (0 : ℝ)) : ‖normalizedHeat μ wave hw hν s‖ ≤ 1 := by
  have hpos := Real.sqrt_pos.mpr (mul_pos hν (show 0 < s.val from s.property))
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro g
  let B := fouriermanHeatL1Bilinear μ wave hw (ν * s.val) (mul_pos hν s.property)
  change ‖(Real.sqrt (ν * s.val) : ℂ) • B f g‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos.le, one_mul]
  have hB : ‖B‖ ≤ (Real.sqrt (ν * s.val))⁻¹ := fourierman_heatL1Bilinear_norm_le μ wave hw _ _
  calc
    _ ≤ Real.sqrt (ν * s.val) * (((Real.sqrt (ν * s.val))⁻¹ * ‖f‖) * ‖g‖) := by
      exact mul_le_mul_of_nonneg_left ((B.le_opNorm₂ f g).trans (by gcongr)) hpos.le
    _ = _ := by field_simp [hpos.ne']

/-- Duhamel's bilinear map in the variable t^(1/4) û(t), with r=t z in
the time integral. The domain can carry counting or Lebesgue measure. -/
noncomputable def fouriermanPathDuhamel (hh : 0 ≤ h) :
    FouriermanPath h (Lp (Vec d) 1 μ) →L[ℂ] FouriermanPath h (Lp (Vec d) 1 μ) →L[ℂ]
      FouriermanPath h (Lp (Vec d) 1 μ) :=
  fouriermanWeightedDuhamel ν hh (normalizedHeat μ wave hw hν)
    (normalizedHeat_continuous μ wave hw hν) (normalizedHeat_bound μ wave hw hν)

/-- A supplied weighted linear trajectory determines a unique local mild
Fourier trajectory in the contraction ball for the projected heat nonlinearity. -/
theorem fourierman_mild_path_existsUnique (hh : 0 ≤ h) (A : FouriermanPath h (Lp (Vec d) 1 μ))
    {M : ℝ} (hA : ‖A‖ ≤ M)
    (hsmall : (h ^ (1 / 4 : ℝ) / Real.sqrt ν * Real.pi) * M ≤ 1 / 8) :
    ∃! u, ‖u‖ ≤ 2 * M ∧ u = A - fouriermanPathDuhamel μ wave hw hν hh u u := by
  apply fourierman_quadratic_fixed_point A _ hA
  exact (mul_le_mul_of_nonneg_right (fourierman_weightedDuhamel_norm_le ν hh _ _ _)
    ((norm_nonneg A).trans hA)).trans hsmall

end PhysicalPath

end Mejor.Fourierman
#print axioms Mejor.Fourierman.fourierman_mild_path_existsUnique

namespace Mejor.Fourierman
open MeasureTheory Filter
open scoped Topology

/-- Turn the linear heat bound on Fourier amplitudes into a continuous
weighted L¹ path, with its pointwise Fourier representative at each time. -/
theorem fourierman_linear_path_of_heat_bound {G V : Type*} [MeasurableSpace G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (μ : Measure G) (f : G → V) (hf : Measurable f) (radius : G → ℝ) (hr : Measurable radius)
    {ν h M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hfree : ∀ t : ℝ, 0 < t →
      Integrable (fun x => Real.exp (-(ν * t * radius x ^ 2)) * ‖f x‖) μ ∧
        t ^ (1 / 4 : ℝ) * (∫ x, Real.exp (-(ν * t * radius x ^ 2)) * ‖f x‖ ∂μ) ≤ M) :
    ∃ A : FouriermanPath h (Lp V 1 μ), ‖A‖ ≤ M ∧ ∀ t : Set.Ioc (0 : ℝ) h,
      (A t : G → V) =ᵐ[μ] fun x => t.val ^ (1 / 4 : ℝ) • (Real.exp (-(ν * t.val * radius x ^ 2)) • f x) := by
  let v (t : ℝ) (x : G) := Real.exp (-(ν * t * radius x ^ 2)) • f x
  have hm (t : ℝ) : Measurable (v t) := by dsimp [v]; fun_prop
  have hn (t : ℝ) (x : G) : ‖v t x‖ = Real.exp (-(ν * t * radius x ^ 2)) * ‖f x‖ := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hi (t : ℝ) (ht : 0 < t) : Integrable (v t) μ :=
    ((hfree t ht).1).mono' (hm t).aestronglyMeasurable (Eventually.of_forall fun x => (hn t x).le)
  let L (t : Set.Ioc (0 : ℝ) h) : Lp V 1 μ := (hi t.val t.property.1).toL1 _
  have repr (t : Set.Ioc (0 : ℝ) h) : (L t : G → V) =ᵐ[μ] v t.val :=
    (hi t.val t.property.1).coeFn_toL1
  have hc : Continuous L := by
    rw [continuous_iff_continuousAt]
    intro t
    let a := t.val / 2
    have hpos : 0 < t.val := t.property.1
    have ha : 0 < a := by dsimp [a]; positivity
    have hat : a < t.val := by dsimp [a]; linarith
    let diff (s : Set.Ioc (0 : ℝ) h) (x : G) := ‖v s.val x - v t.val x‖
    have bound (s : ℝ) (hs : a ≤ s) (x : G) : ‖v s x‖ ≤ ‖v a x‖ := by
      rw [hn, hn]
      gcongr
    have hcont : ContinuousAt (fun s => ∫ x, diff s x ∂μ) t := by
      apply continuousAt_of_dominated (bound := fun x => 2 * ‖v a x‖)
      · exact Eventually.of_forall fun s => ((hm s.val).sub (hm t.val)).norm.aestronglyMeasurable
      · filter_upwards [continuous_subtype_val.continuousAt (lt_mem_nhds hat)] with s hs
        exact Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (by linarith [bound s.val (le_of_lt hs) x, bound t.val hat.le x])
      · exact (hi a ha).norm.const_mul 2
      · exact Eventually.of_forall fun x => by dsimp [diff, v]; fun_prop
    have hlim : Tendsto (fun s => ∫ x, diff s x ∂μ) (𝓝 t) (𝓝 0) := by
      simpa only [ContinuousAt, diff, sub_self, norm_zero, integral_zero] using hcont
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply hlim.congr
    intro s
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [repr s, repr t, Lp.coeFn_sub (L s) (L t)] with x hs ht hx
    rw [hx, Pi.sub_apply, hs, ht]
  let W (t : Set.Ioc (0 : ℝ) h) := t.val ^ (1 / 4 : ℝ) • L t
  have hW : Continuous W := (continuous_subtype_val.rpow_const (fun _ => Or.inr (by norm_num))).smul hc
  have hb (t : Set.Ioc (0 : ℝ) h) : ‖W t‖ ≤ M := by
    dsimp only [W]
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg t.property.1.le _)]
    change t.val ^ _ * ‖(hi t.val t.property.1).toL1 _‖ ≤ M
    rw [L1.norm_of_fun_eq_integral_norm]
    simpa only [hn] using (hfree t.val t.property.1).2
  let A := BoundedContinuousFunction.ofNormedAddCommGroup W hW M hb
  refine ⟨A, (BoundedContinuousFunction.norm_le hM).mpr hb, ?_⟩
  intro t
  filter_upwards [Lp.coeFn_smul (t.val ^ (1 / 4 : ℝ)) (L t), repr t] with x hx hx'
  change (t.val ^ (1 / 4 : ℝ) • L t) x = _
  rw [hx, Pi.smul_apply, hx']

end Mejor.Fourierman
#print axioms Mejor.Fourierman.fourierman_linear_path_of_heat_bound
namespace Mejor.Fourierman
open MeasureTheory

/-- Uniform weighted free heat norm supplied by a slice of budget Q.
C is the constant in the Gaussian mass bound on the frequency domain. -/
noncomputable def fouriermanSliceSize (C ν Q : ℝ) : ℝ :=
  Real.sqrt (C * (Real.sqrt (Real.pi / (2 * (ν * (2 * Real.pi) ^ 2))) / 2)) * Real.sqrt Q

/-- A positive horizon for the weighted path contraction. Any finite
horizon is available for the zero slice. -/
noncomputable def fouriermanRestartTime (ν M : ℝ) : ℝ :=
  if M = 0 then 1 else (Real.sqrt ν / (8 * Real.pi * M)) ^ 4

theorem fourierman_restart_time_pos {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M) :
    0 < fouriermanRestartTime ν M := by
  unfold fouriermanRestartTime
  split
  · exact zero_lt_one
  · have : 0 < M := lt_of_le_of_ne hM (Ne.symm (by assumption))
    positivity

theorem fourierman_restart_time_small {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M) :
    (fouriermanRestartTime ν M ^ (1 / 4 : ℝ) / Real.sqrt ν * Real.pi) * M ≤ 1 / 8 := by
  by_cases hm : M = 0
  · simp [hm]
  have hp := lt_of_le_of_ne hM (Ne.symm hm)
  rw [fouriermanRestartTime, if_neg hm, ← Real.rpow_natCast_mul (by positivity)]
  norm_num
  apply le_of_eq
  field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr hν).ne', hm]

private theorem weighted_slice_factor (C D t : ℝ) (hD : 0 < D) (ht : 0 < t) :
    t ^ (1 / 4 : ℝ) * Real.sqrt (C * (Real.sqrt (Real.pi / (2 * (D * t))) / 2)) =
      Real.sqrt (C * (Real.sqrt (Real.pi / (2 * D)) / 2)) := by
  have he : Real.pi / (2 * (D * t)) = (Real.pi / (2 * D)) / t := by ring
  have h : t ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt t) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
    norm_num
  rw [h, ← Real.sqrt_mul (Real.sqrt_nonneg _), he, Real.sqrt_div (by positivity)]
  congr 1
  field_simp [(Real.sqrt_pos.mpr ht).ne']


/-- For nonzero Fourier budget and positive domain constant, the constructed
restart length has the exact reciprocal squared-budget dependence. -/
theorem fourierman_restart_time_eq {C ν Q : ℝ} (hC : 0 < C) (hν : 0 < ν) (hQ : 0 < Q) :
    fouriermanRestartTime ν (fouriermanSliceSize C ν Q) =
      ν ^ 3 / (128 * Real.pi ^ 3 * C ^ 2 * Q ^ 2) := by
  let D := ν * (2 * Real.pi) ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  let A := C * (Real.sqrt (Real.pi / (2 * D)) / 2)
  have hA : 0 < A := by dsimp [A]; positivity
  have hM : 0 < fouriermanSliceSize C ν Q := mul_pos (Real.sqrt_pos.mpr hA) (Real.sqrt_pos.mpr hQ)
  rw [fouriermanRestartTime, if_neg hM.ne']
  change (Real.sqrt ν / (8 * Real.pi * (Real.sqrt A * Real.sqrt Q))) ^ 4 = _
  have fourth {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ^ 4 = x ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hx]
  simp only [div_pow, mul_pow, fourth hν.le, fourth hA.le, fourth hQ.le]
  dsimp only [A]
  rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
  dsimp [D]
  field_simp [Real.pi_ne_zero, hν.ne', hC.ne', hQ.ne']
  ring

section Slices

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {d : ℕ}
local notation "Vec" n => EuclideanSpace ℂ (Fin n)
variable [MeasurableSpace (Vec d)] [BorelSpace (Vec d)]

/-- A local Fourier restart consists of the actual free heat path and the
unique solution of its projected quadratic equation inside the contraction ball. -/
def FouriermanRestarts (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant]
    (wave : G → Vec d) (hw : Measurable wave) (f : G → Vec d)
    {ν : ℝ} (hν : 0 < ν) (M h : ℝ) (hh : 0 ≤ h) : Prop :=
  ∃ A : FouriermanPath h (Lp (Vec d) 1 μ), ‖A‖ ≤ M ∧
    (∀ t : Set.Ioc (0 : ℝ) h, (A t : G → Vec d) =ᵐ[μ] fun x =>
      t.val ^ (1 / 4 : ℝ) • (Real.exp (-(ν * t.val * ‖wave x‖ ^ 2)) • f x)) ∧
    ∃! u, ‖u‖ ≤ 2 * M ∧ u = A - fouriermanPathDuhamel μ wave hw hν hh u u

private theorem restart_of_slice_bound (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant]
    (wave : G → Vec d) (hw : Measurable wave) (f : G → Vec d) (hf : Measurable f)
    (radius : G → ℝ) (hwave : ∀ x, ‖wave x‖ = 2 * Real.pi * radius x)
    {ν C Q : ℝ} (hν : 0 < ν)
    (hs : ∀ b : ℝ, 0 < b → Integrable (fun x => Real.exp (-b * radius x ^ 2) * ‖f x‖) μ ∧
      (∫ x, Real.exp (-b * radius x ^ 2) * ‖f x‖ ∂μ) ≤
        Real.sqrt (C * (Real.sqrt (Real.pi / (2 * b)) / 2)) * Real.sqrt Q) :
    let M := fouriermanSliceSize C ν Q
    FouriermanRestarts μ wave hw f hν M (fouriermanRestartTime ν M)
      (fourierman_restart_time_pos hν (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).le := by
  let M := fouriermanSliceSize C ν Q
  have hM : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  let D := ν * (2 * Real.pi) ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hfree (t : ℝ) (ht : 0 < t) := hs (D * t) (mul_pos hD ht)
  obtain ⟨A, hA, ha⟩ := fourierman_linear_path_of_heat_bound (h := fouriermanRestartTime ν M)
    μ f hf (fun x => ‖wave x‖) hw.norm hν hM (by
      intro t ht
      have he (x : G) : -(ν * t * ‖wave x‖ ^ 2) = -(D * t) * radius x ^ 2 := by rw [hwave]; dsimp [D]; ring
      simp_rw [he]
      refine ⟨(hfree t ht).1, (mul_le_mul_of_nonneg_left (hfree t ht).2 (Real.rpow_nonneg ht.le _)).trans_eq ?_⟩
      rw [← mul_assoc, weighted_slice_factor C D t hD ht]
      rfl)
  exact ⟨A, hA, ha, fourierman_mild_path_existsUnique μ wave hw hν
    (fourierman_restart_time_pos hν hM).le A hA (fourierman_restart_time_small hν hM)⟩

end Slices

/-- Complex Fourier wavevector for phase exp(-2πi x·ξ). -/
noncomputable def fouriermanWave {d : ℕ} (k : Fin d → ℝ) : EuclideanSpace ℂ (Fin d) :=
  (2 * Real.pi : ℝ) • WithLp.toLp 2 (fun i => (k i : ℂ))

theorem fourierman_wave_norm {d : ℕ} (k : Fin d → ℝ) :
    ‖fouriermanWave k‖ = 2 * Real.pi * Real.sqrt (∑ i, k i ^ 2) := by
  rw [fouriermanWave, norm_smul, Real.norm_of_nonneg (by positivity), EuclideanSpace.norm_eq]
  simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem continuous_fouriermanWave {d : ℕ} : Continuous (fouriermanWave (d := d)) :=
  (continuous_const (y := (2 * Real.pi : ℝ))).smul ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)))

/-- The measured local Fourier restart in every positive Euclidean dimension
for a measurable vector amplitude of finite Fourierman slice budget. -/
theorem fourierman_euclidean_restart {d : ℕ} [NeZero d] {ν : ℝ} (hν : 0 < ν)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) (hf : Measurable f)
    (hQ : Integrable (fun ξ => ‖ξ‖ ^ (d - 1) * ‖f ξ‖ ^ 2) volume) :
    let wave := fun ξ : EuclideanSpace ℝ (Fin d) => fouriermanWave ξ.ofLp
    let C := (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    let Q := ∫ ξ, ‖ξ‖ ^ (d - 1) * ‖f ξ‖ ^ 2
    let M := fouriermanSliceSize C ν Q
    FouriermanRestarts volume wave (continuous_fouriermanWave.comp (PiLp.continuous_ofLp 2 _)).measurable f hν M
      (fouriermanRestartTime ν M) (fourierman_restart_time_pos hν (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).le := by
  refine restart_of_slice_bound (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (fun ξ => fouriermanWave ξ.ofLp) (continuous_fouriermanWave.comp (PiLp.continuous_ofLp 2 _)).measurable
    f hf (fun ξ => ‖ξ‖) ?_ hν ?_
  · intro ξ
    rw [fourierman_wave_norm, EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]
  · intro b hb
    simpa only [finrank_euclideanSpace_fin] using fourierman_euclidean_heat_fourierL1 volume hb f
      (by simpa only [finrank_euclideanSpace_fin] using hQ)

/-- The corresponding restart on the periodic lattice uses counting measure
and the native mean-zero condition. -/
theorem fourierman_periodic_restart {d : ℕ} {ν : ℝ} (hν : 0 < ν)
    (f : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d)) (hzero : f 0 = 0)
    (hQ : Summable (fun k => fouriermanLatticeLength k ^ (d - 1) * ‖f k‖ ^ 2)) :
    let wave := fun k : Fin d → ℤ => fouriermanWave (fun i => (k i : ℝ))
    let Q := ∑' k, fouriermanLatticeLength k ^ (d - 1) * ‖f k‖ ^ 2
    let M := fouriermanSliceSize (2 * d * (3 : ℝ) ^ (d - 1)) ν Q
    FouriermanRestarts Measure.count wave (measurable_of_countable _) f hν M
      (fouriermanRestartTime ν M) (fourierman_restart_time_pos hν (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).le := by
  refine restart_of_slice_bound (Measure.count : Measure (Fin d → ℤ))
    (fun k => fouriermanWave (fun i => (k i : ℝ))) (measurable_of_countable _)
    f (measurable_of_countable _) fouriermanLatticeLength ?_ hν ?_
  · intro k
    exact fourierman_wave_norm _
  · intro b hb
    obtain ⟨hs, he⟩ := fourierman_periodic_heat_fourierL1 f hzero hb hQ
    have hn (k : Fin d → ℤ) : 0 ≤ Real.exp (-b * fouriermanLatticeLength k ^ 2) * ‖f k‖ :=
      mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    have hi := integrable_count_iff.mpr (by simpa only [Real.norm_of_nonneg (hn _)] using hs :
      Summable (fun k => ‖Real.exp (-b * fouriermanLatticeLength k ^ 2) * ‖f k‖‖))
    refine ⟨hi, ?_⟩
    rw [integral_countable hi]
    simpa only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul] using he

end Mejor.Fourierman

#print axioms Mejor.Fourierman.fourierman_periodic_restart
#print axioms Mejor.Fourierman.fourierman_euclidean_restart

namespace Mejor.Fourierman
open MeasureTheory
open scoped Topology

/-- Recover the Fourier amplitude from the quarter-power weighted path. -/
noncomputable def fouriermanUnweight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} (F : FouriermanPath h E) (r : ℝ) : E :=
  if hr : r ∈ Set.Ioc 0 h then r ^ (-(1 / 4 : ℝ)) • F ⟨r, hr⟩ else 0

private theorem restart_kernel_scaling {ν t z : ℝ} (hv : 0 < ν) (ht : 0 < t) (hz : z ∈ Set.Ioo 0 1) :
    (z ^ (-(1 / 2 : ℝ)) * (1 - z) ^ (-(1 / 2 : ℝ))) * Real.sqrt (ν * (t * (1 - z))) =
      (Real.sqrt ν * t) * ((t * z) ^ (-(1 / 4 : ℝ)) * (t * z) ^ (-(1 / 4 : ℝ))) := by
  have htz : 0 < t * z := mul_pos ht hz.1
  have hgap := sub_pos.mpr hz.2
  rw [← Real.rpow_add htz]
  norm_num
  rw [Real.rpow_neg hz.1.le, Real.rpow_neg hgap.le, Real.rpow_neg htz.le,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul hv.le, Real.sqrt_mul ht.le, Real.sqrt_mul ht.le]
  field_simp [(Real.sqrt_pos.mpr hz.1).ne', (Real.sqrt_pos.mpr ht).ne', (Real.sqrt_pos.mpr hgap).ne']
  nlinarith [Real.sq_sqrt ht.le]

section Elapsed
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {d : ℕ} (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant]
local notation "Vec" n => EuclideanSpace ℂ (Fin n)
variable [MeasurableSpace (Vec d)] [BorelSpace (Vec d)] (wave : G → Vec d) (hw : Measurable wave)
    {ν h : ℝ} (hν : 0 < ν)

/-- Projected convection at the actual elapsed lag t-r in Fourier L¹. -/
noncomputable def fouriermanLaggedConvection (t : ℝ) (u v : ℝ → Lp (Vec d) 1 μ) (r : ℝ) : Lp (Vec d) 1 μ :=
  if hr : r < t then fouriermanHeatL1Bilinear μ wave hw (ν * (t - r))
    (mul_pos hν (sub_pos.mpr hr)) (u r) (v r) else 0

/-- The elapsed-time convolution is Bochner integrable and represents the weighted Picard integral. -/
theorem fourierman_elapsed_duhamel (hh : 0 ≤ h) (F H : FouriermanPath h (Lp (Vec d) 1 μ))
    (t : Set.Ioc (0 : ℝ) h) :
    IntervalIntegrable (fouriermanLaggedConvection μ wave hw hν t.val
      (fouriermanUnweight F) (fouriermanUnweight H)) volume 0 t.val ∧
    fouriermanPathDuhamel μ wave hw hν hh F H t =
      t.val ^ (1 / 4 : ℝ) • ∫ r in (0 : ℝ)..t.val,
        fouriermanLaggedConvection μ wave hw hν t.val (fouriermanUnweight F) (fouriermanUnweight H) r := by
  let Z := Set.Ioo (0 : ℝ) 1
  let : MeasureSpace Z := Measure.Subtype.measureSpace
  let J := fouriermanLaggedConvection μ wave hw hν t.val (fouriermanUnweight F) (fouriermanUnweight H)
  let tZ (z : Z) : Set.Ioc (0 : ℝ) h := ⟨t.val * z.val, mul_pos t.property.1 z.property.1,
    (mul_le_of_le_one_right t.property.1.le z.property.2.le).trans t.property.2⟩
  let lag (z : Z) := ν * (t.val * (1 - z.val))
  have hl (z : Z) : 0 < lag z := mul_pos hν (mul_pos t.property.1 (sub_pos.mpr z.property.2))
  let B (z : Z) := fouriermanHeatL1Bilinear μ wave hw (lag z) (hl z) (F (tZ z)) (H (tZ z))
  let K (z : Z) := (z.val ^ (-(1 / 2 : ℝ)) * (1 - z.val) ^ (-(1 / 2 : ℝ))) •
    ((Real.sqrt (lag z) : ℂ) • B z)
  have he (z : Z) : K z = (Real.sqrt ν * t.val) • J (t.val * z.val) := by
    have hr : t.val * z.val < t.val := by simpa using mul_lt_mul_of_pos_left z.property.2 t.property.1
    have he_lag : ν * (t.val - t.val * z.val) = lag z := by dsimp [lag]; ring
    have hm : t.val * z.val ∈ Set.Ioc (0 : ℝ) h := (tZ z).property
    dsimp only [J]
    rw [fouriermanLaggedConvection, dif_pos hr, fouriermanUnweight, dif_pos hm, fouriermanUnweight, dif_pos hm]
    simp only [ContinuousLinearMap.map_smul_of_tower, smul_apply]
    dsimp only [K, B]
    have coeAct (a : ℝ) (v : Lp (Vec d) 1 μ) : (a : ℂ) • v = a • v := by
      calc
        (a : ℂ) • v = (a • (1 : ℂ)) • v := by rw [Complex.real_smul, mul_one]
        _ = a • ((1 : ℂ) • v) := smul_assoc _ _ _
        _ = _ := by rw [one_smul]
    rw [coeAct]
    simp only [smul_smul]
    congr 1
    · simpa only [mul_assoc] using restart_kernel_scaling hν t.property.1 z.property
    · congr 2
      simp only [he_lag]
  constructor
  · have hK : Integrable K := pathIntegrand_integrable (normalizedHeat μ wave hw hν)
      (normalizedHeat_continuous μ wave hw hν) (normalizedHeat_bound μ wave hw hν) F H t
    have hc : Real.sqrt ν * t.val ≠ 0 := (mul_pos (Real.sqrt_pos.mpr hν) t.property.1).ne'
    have hJ : Integrable (fun z : Z => J (t.val * z.val)) := by
      refine (hK.smul (Real.sqrt ν * t.val)⁻¹).congr (Filter.Eventually.of_forall fun z => ?_)
      change (Real.sqrt ν * t.val)⁻¹ • K z = _
      rw [he, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hi : IntegrableOn (fun z => J (t.val * z)) (Set.Ioo 0 1) :=
      (integrableOn_iff_comap_subtypeVal measurableSet_Ioo).2 hJ
    apply (IntervalIntegrable.comp_mul_left_iff (c := t.val) t.property.1.ne').mp
    rw [zero_div, div_self t.property.1.ne', intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    simpa only [IntegrableOn, restrict_Ioo_eq_restrict_Ioc] using hi
  · change (t.val ^ (1 / 4 : ℝ) / Real.sqrt ν) • (∫ z, K z) = t.val ^ (1 / 4 : ℝ) • ∫ r in (0 : ℝ)..t.val, J r
    have hi : (∫ z, K z) = (Real.sqrt ν * t.val) • ∫ z : Z, J (t.val * z.val) := by
      rw [← integral_smul]
      exact integral_congr_ae (Filter.Eventually.of_forall he)
    rw [hi, integral_subtype measurableSet_Ioo (fun z => J (t.val * z)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      smul_smul, show t.val ^ (1 / 4 : ℝ) / Real.sqrt ν * (Real.sqrt ν * t.val) =
        t.val ^ (1 / 4 : ℝ) * t.val by field_simp [(Real.sqrt_pos.mpr hν).ne'], ← smul_smul,
      intervalIntegral.smul_integral_comp_mul_left, mul_zero, mul_one]


/-- Undo the time weight and the substitution r=t z in the Picard integral. -/
theorem fourierman_pathDuhamel_eq_elapsed (hh : 0 ≤ h) (F H : FouriermanPath h (Lp (Vec d) 1 μ))
    (t : Set.Ioc (0 : ℝ) h) :
    fouriermanPathDuhamel μ wave hw hν hh F H t =
      t.val ^ (1 / 4 : ℝ) • ∫ r in (0 : ℝ)..t.val,
        fouriermanLaggedConvection μ wave hw hν t.val (fouriermanUnweight F) (fouriermanUnweight H) r :=
  (fourierman_elapsed_duhamel μ wave hw hν hh F H t).2

/-- The weighted fixed point equation is equivalent to the usual elapsed-time
mild equation at each positive time of the restart. -/
theorem fourierman_mild_iff_elapsed (hh : 0 ≤ h) (A U : FouriermanPath h (Lp (Vec d) 1 μ)) :
    U = A - fouriermanPathDuhamel μ wave hw hν hh U U ↔
      ∀ t : Set.Ioc (0 : ℝ) h, fouriermanUnweight U t.val = fouriermanUnweight A t.val -
        ∫ r in (0 : ℝ)..t.val, fouriermanLaggedConvection μ wave hw hν t.val
          (fouriermanUnweight U) (fouriermanUnweight U) r := by
  have inv (t : Set.Ioc (0 : ℝ) h) :
      t.val ^ (-(1 / 4 : ℝ)) * t.val ^ (1 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add t.property.1, neg_add_cancel, Real.rpow_zero]
  constructor
  · intro hu t
    have e := congrArg (fun p : FouriermanPath h (Lp (Vec d) 1 μ) => p t) hu
    change U t = A t - fouriermanPathDuhamel μ wave hw hν hh U U t at e
    rw [fourierman_pathDuhamel_eq_elapsed] at e
    simpa only [fouriermanUnweight, dif_pos t.property, smul_sub, smul_smul, inv, one_smul] using
      congrArg (fun x : Lp (Vec d) 1 μ => t.val ^ (-(1 / 4 : ℝ)) • x) e
  · intro hu
    apply BoundedContinuousFunction.ext
    intro t
    change U t = A t - fouriermanPathDuhamel μ wave hw hν hh U U t
    rw [fourierman_pathDuhamel_eq_elapsed]
    have e := hu t
    simp only [fouriermanUnweight, dif_pos t.property] at e
    simpa only [smul_sub, smul_smul, mul_comm (t.val ^ (1 / 4 : ℝ)) _, inv, one_smul] using
      congrArg (fun x : Lp (Vec d) 1 μ => t.val ^ (1 / 4 : ℝ) • x) e

/-- Restrict a weighted path to a shorter initial time interval. -/
def fouriermanPathRestrict {E : Type*} [PseudoMetricSpace E] {b h : ℝ} (hb : b ≤ h)
    (F : FouriermanPath h E) : FouriermanPath b E :=
  F.compContinuous ⟨Set.inclusion (Set.Ioc_subset_Ioc_right hb), continuous_inclusion _⟩

theorem fourierman_restrict_norm {E : Type*} [NormedAddCommGroup E] {b h : ℝ} (hb : b ≤ h)
    (F : FouriermanPath h E) : ‖fouriermanPathRestrict hb F‖ ≤ ‖F‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg F)).2 fun t => F.norm_coe_le_norm (Set.inclusion (Set.Ioc_subset_Ioc_right hb) t)

/-- An elapsed-time solution in the same ball agrees with the restart
throughout any shorter initial interval on which it is given. -/
theorem fourierman_eq_on_mild_overlap {b M : ℝ} (hb : 0 ≤ b) (hbh : b ≤ h)
    (A U : FouriermanPath h (Lp (Vec d) 1 μ)) (V : FouriermanPath b (Lp (Vec d) 1 μ))
    (hA : ‖A‖ ≤ M) (hU : ‖U‖ ≤ 2 * M) (hV : ‖V‖ ≤ 2 * M)
    (hsmall : (b ^ (1 / 4 : ℝ) / Real.sqrt ν * Real.pi) * M ≤ 1 / 8)
    (hfix : U = A - fouriermanPathDuhamel μ wave hw hν (hb.trans hbh) U U)
    (hmild : ∀ t : Set.Ioc (0 : ℝ) b, fouriermanUnweight V t.val =
      fouriermanUnweight (fouriermanPathRestrict hbh A) t.val -
        ∫ r in (0 : ℝ)..t.val, fouriermanLaggedConvection μ wave hw hν t.val
          (fouriermanUnweight V) (fouriermanUnweight V) r) :
    V = fouriermanPathRestrict hbh U := by
  apply (fourierman_mild_path_existsUnique μ wave hw hν hb (fouriermanPathRestrict hbh A)
    ((fourierman_restrict_norm hbh A).trans hA) hsmall).unique
  · exact ⟨hV, (fourierman_mild_iff_elapsed μ wave hw hν hb _ _).2 hmild⟩
  · refine ⟨(fourierman_restrict_norm hbh U).trans hU, ?_⟩
    exact congrArg (fouriermanPathRestrict hbh) hfix

end Elapsed
end Mejor.Fourierman
#print axioms Mejor.Fourierman.fourierman_pathDuhamel_eq_elapsed
#print axioms Mejor.Fourierman.fourierman_mild_iff_elapsed
#print axioms Mejor.Fourierman.fourierman_eq_on_mild_overlap


namespace Mejor.Fourierman
open MeasureTheory
open scoped InnerProductSpace
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {d : ℕ}
local notation "V" => EuclideanSpace ℂ (Fin d)

/-- Frequency-moment expansion of the measured restart convection into its
individual flux rows for counting or Lebesgue measure. -/
theorem fourierman_heat_flux_rows (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant]
    [MeasurableSpace V] [BorelSpace V] (wave : G → V) (hw : Measurable wave)
    (f g : Lp V 1 μ) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ ξ ∂μ, fouriermanHeatL1Bilinear μ wave hw b hb f g ξ =
      Real.exp (-b * ‖wave ξ‖ ^ 2) • (ℂ ∙ wave ξ)ᗮ.starProjection
        (Complex.I • ∑ j : Fin d, (starRingEnd ℂ (wave ξ j)) •
          ∫ y, (f y j) • g (ξ - y) ∂μ) := by
  let B (j : Fin d) : V →L[ℂ] V →L[ℂ] V :=
    (PiLp.proj 2 (fun _ : Fin d => ℂ) j).smulRight (ContinuousLinearMap.id ℂ V)
  have hf := L1.integrable_coeFn f
  have hg := L1.integrable_coeFn g
  have hslice := ae_all_iff.mpr (fun j => hf.ae_convolution_exists (B j) hg)
  filter_upwards [fourierman_heatL1Bilinear_ae μ wave hw b hb f g, hslice] with ξ hconv hi
  rw [hconv]
  let w := wave ξ
  let P := (ℂ ∙ w)ᗮ.starProjection
  let F (j : Fin d) (y : G) := starRingEnd ℂ (w j) • ((f y j) • (g (ξ - y)))
  have hint (j : Fin d) : Integrable (F j) μ := Integrable.smul (starRingEnd ℂ (w j)) (hi j)
  change (∫ y, Real.exp (-b * ‖w‖ ^ 2) •
    ((Complex.I * inner ℂ w (f y)) • P (g (ξ - y))) ∂μ) = _
  rw [integral_smul]
  congr 1
  have point (y : G) : (Complex.I * inner ℂ w (f y)) • P (g (ξ - y)) =
      P (Complex.I • ∑ j, F j y) := by
    rw [map_smul, map_sum, PiLp.inner_apply, mul_smul, Finset.sum_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [F]
    rw [map_smul, map_smul, smul_smul, RCLike.inner_apply, mul_comm]
  simp_rw [point]
  have hsum : Integrable (fun y => Complex.I • ∑ j, F j y) μ :=
    Integrable.smul Complex.I (integrable_finsetSum Finset.univ (fun j _ => hint j))
  rw [P.integral_comp_comm hsum,
    integral_smul, integral_finsetSum _ (fun j _ => hint j)]
  simp only [F, integral_smul]
  rfl

end Mejor.Fourierman

namespace Mejor.Fourierman
open MeasureTheory

private theorem restart_first_crossing {b L : ℝ} {q : ℝ → ℝ} (hc : ContinuousOn q (Set.Icc 0 b))
    (h₀ : q 0 < L)
    (hkeep : ∀ t ∈ Set.Ioc 0 b, (∀ r ∈ Set.Ioc 0 t, q r ≤ L) → q t < L) :
    ∀ t ∈ Set.Ioc 0 b, q t < L := by
  let S := Set.Icc 0 b ∩ q ⁻¹' ({L} : Set ℝ)
  have hcS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) Set.inter_subset_left
  have hit {t : ℝ} (ht : t ∈ Set.Icc 0 b) (h : L ≤ q t) : ∃ s ∈ Set.Icc 0 t, q s = L :=
    intermediate_value_Icc ht.1 (hc.mono (Set.Icc_subset_Icc_right ht.2)) ⟨h₀.le, h⟩
  intro t ht
  by_contra! h
  obtain ⟨s, hs, hsL⟩ := hit ⟨ht.1.le, ht.2⟩ h
  obtain ⟨m, hm, hmin⟩ := hcS.exists_isLeast ⟨s, ⟨hs.1, hs.2.trans ht.2⟩, hsL⟩
  have hmL : q m = L := hm.2
  have hm₀ : 0 < m := lt_of_le_of_ne hm.1.1 (by rintro rfl; exact h₀.ne hmL)
  have hbefore (r : ℝ) (hr : r ∈ Set.Ioc 0 m) : q r ≤ L := by
    by_contra! h
    obtain ⟨s, hs, he⟩ := hit ⟨hr.1.le, hr.2.trans hm.1.2⟩ h.le
    have hms := hmin (show s ∈ S from ⟨⟨hs.1, hs.2.trans (hr.2.trans hm.1.2)⟩, he⟩)
    have heq : r = m := le_antisymm hr.2 (hms.trans hs.2)
    exact h.ne' (heq ▸ hmL)
  exact (hkeep m ⟨hm₀,hm.1.2⟩ hbefore).ne hmL

section InitialTrace
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] {d : ℕ}
local notation "Vec" n => EuclideanSpace ℂ (Fin n)
variable (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant] [MeasurableSpace (Vec d)] [BorelSpace (Vec d)]
  (wave : G → Vec d) (hw : Measurable wave) {ν b M : ℝ} (hν : 0 < ν)

/-- On a full common interval a second fixed point whose weighted norm starts
at zero agrees with the small restart. The quadratic bound prevents its
norm from first reaching the boundary of the contraction ball. -/
theorem fourierman_mild_unique_of_zero_trace (hb : 0 ≤ b) (A U W : FouriermanPath b (Lp (Vec d) 1 μ))
    (hA : ‖A‖ ≤ M) (hU : ‖U‖ ≤ 2*M)
    (hsmall : (b ^ (1 / 4 : ℝ) / Real.sqrt ν * Real.pi) * M ≤ 1 / 8)
    (hfix : U = A - fouriermanPathDuhamel μ wave hw hν hb U U)
    (hW : W = A - fouriermanPathDuhamel μ wave hw hν hb W W)
    (q : ℝ → ℝ) (hc : ContinuousOn q (Set.Icc 0 b)) (hz : q 0 = 0)
    (hq : ∀ t : Set.Ioc (0 : ℝ) b, q t.val = ‖W t‖) : W = U := by
  let K := b ^ (1 / 4 : ℝ) / Real.sqrt ν * Real.pi
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let R := max M ((1 / 8 : ℝ) / (K + 1))
  have hR : 0 < R := lt_of_lt_of_le (by positivity : 0 < (1 / 8 : ℝ) / (K + 1)) (le_max_right _ _)
  have hMR : M ≤ R := le_max_left _ _
  have hKR : K * R ≤ 1/8 := by
    dsimp only [R]
    rw [mul_max_of_nonneg _ _ hK]
    apply max_le hsmall
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  let D := fouriermanPathDuhamel μ wave hw hν hb
  have hD : ‖D‖ ≤ K := fourierman_weightedDuhamel_norm_le ν hb _ _ _
  have huR := hU.trans (mul_le_mul_of_nonneg_left hMR (by norm_num : (0 : ℝ) ≤ 2))
  have huStrict : ‖U‖ < 2*R := by
    have hu : ‖U‖ ≤ ‖A‖ + ‖D U U‖ := (congrArg norm hfix).le.trans (norm_sub_le A (D U U))
    have hdu : ‖D U U‖ ≤ (K * R) * (4 * R) := calc
      _ ≤ ‖D‖ * ‖U‖ * ‖U‖ := D.le_opNorm₂ _ _
      _ ≤ K * (2 * R) * (2 * R) := by gcongr
      _ = _ := by ring
    nlinarith [mul_le_mul_of_nonneg_right hKR (show 0 ≤ 4 * R by positivity), hA.trans hMR]
  have keep (t : ℝ) (ht : t ∈ Set.Ioc 0 b) (htW : ∀ r ∈ Set.Ioc 0 t, q r ≤ 2*R) : q t < 2*R := by
    have htK : t ^ (1 / 4 : ℝ) / Real.sqrt ν * Real.pi * R ≤ 1/8 := by
      refine le_trans ?_ hKR
      dsimp only [K]
      gcongr <;> first | exact ht.1.le | exact ht.2
    have ex := fourierman_mild_path_existsUnique μ wave hw hν ht.1.le (fouriermanPathRestrict ht.2 A)
      ((fourierman_restrict_norm ht.2 A).trans (hA.trans hMR)) htK
    have eq : fouriermanPathRestrict ht.2 W = fouriermanPathRestrict ht.2 U := by
      apply ex.unique
      · refine ⟨(BoundedContinuousFunction.norm_le (by positivity)).2 (fun r => ?_),
          congrArg (fouriermanPathRestrict ht.2) hW⟩
        exact (hq ⟨r.val, r.property.1, r.property.2.trans ht.2⟩).ge.trans (htW r r.property)
      · exact ⟨(fourierman_restrict_norm ht.2 U).trans huR, congrArg (fouriermanPathRestrict ht.2) hfix⟩
    have eqt := congrArg (fun f : FouriermanPath t (Lp (Vec d) 1 μ) => f ⟨t, ht.1, le_rfl⟩) eq
    change W ⟨t, ht⟩ = U ⟨t, ht⟩ at eqt
    rw [hq ⟨t, ht⟩, eqt]
    exact (U.norm_coe_le_norm _).trans_lt huStrict
  have hall := restart_first_crossing hc (show q 0 < 2*R by rw [hz]; positivity) keep
  apply (fourierman_mild_path_existsUnique μ wave hw hν hb A (hA.trans hMR) hKR).unique
  · exact ⟨(BoundedContinuousFunction.norm_le (by positivity)).2 (fun t => (hq t).ge.trans (hall t t.property).le), hW⟩
  · exact ⟨huR, hfix⟩
end InitialTrace

end Mejor.Fourierman
#print axioms Mejor.Fourierman.fourierman_mild_unique_of_zero_trace
