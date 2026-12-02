import PriorityIdentities.FouriermanHeat
import PriorityIdentities.FouriermanWholeSpace
import PriorityIdentities.FouriermanLattice
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Contracting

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
  have hc : ContractingWith (1 / 2) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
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
  have : Nonempty D := ⟨⟨0, (memD 0).mpr (by simpa using (show 0 ≤ 2 * M by positivity))⟩⟩
  have : IsClosed D := Metric.isClosed_closedBall
  let u := hc.fixedPoint Φ
  refine ⟨u.val, ⟨(memD _).mp u.property, (congrArg Subtype.val hc.fixedPoint_isFixedPt).symm⟩, ?_⟩
  rintro v ⟨hv, he⟩
  let w : D := ⟨v, (memD _).mpr hv⟩
  have hw : Function.IsFixedPt Φ w := Subtype.ext he.symm
  exact congrArg Subtype.val (hc.fixedPoint_unique hw)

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
