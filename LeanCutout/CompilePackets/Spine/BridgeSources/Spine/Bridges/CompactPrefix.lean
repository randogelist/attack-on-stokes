import Spine.Bridges.PeriodicClassical
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Whole-space energy identities for a compact correction
Generalized from the bundled NavierStokesAndEuler source, commit
f9e8bc5b38b6e212696e8a30e3e91517af887bbd, files R3.CompactTimeIntegral
and R3.CompactEnergy under the Apache 2.0 license. Compact support of the
tested correction suffices for transport by a noncompact background field.
-/

noncomputable section
namespace AttackOnStokes.Bridges.CompactPrefix
open PeriodicClassical Set Filter MeasureTheory Function
open scoped Topology BigOperators ContDiff InnerProductSpace
variable {k : ℕ}

variable {E : Type*} [NormedAddCommGroup E]

/-- Joint continuity on a time set gives continuity of each spatial slice. -/
theorem continuous_slice {F : ℝ × DomainSpace k → E} {s : Set ℝ}
    (hF : ContinuousOn F (s ×ˢ univ)) {t : ℝ} (ht : t ∈ s) :
    Continuous (fun x : DomainSpace k => F (t, x)) := by
  exact hF.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ht, mem_univ _⟩)

/-- A continuous spatial slice supported in a fixed compact set is integrable. -/
theorem integrable_slice {F : ℝ × DomainSpace k → E} {s : Set ℝ} {K : Set (DomainSpace k)}
    (hK : IsCompact K) (hF : ContinuousOn F (s ×ˢ univ))
    (hsupp : ∀ t ∈ s, ∀ x ∉ K, F (t, x) = 0) {t : ℝ} (ht : t ∈ s) :
    Integrable (fun x : DomainSpace k => F (t, x)) := by
  have hsupport : Function.support (fun x : DomainSpace k => F (t, x)) ⊆ K := by
    intro x hx
    by_contra hxK
    exact hx (hsupp t ht x hxK)
  exact (integrableOn_iff_integrable_of_support_subset hsupport).mp
    ((continuous_slice hF ht).continuousOn.integrableOn_compact hK)

variable [NormedSpace ℝ E]

/-- Ordinary spatial integration preserves continuity on the time set under
uniform compact support. In particular the time set may be a closed interval. -/
theorem continuousOn_integral {F : ℝ × DomainSpace k → E} {s : Set ℝ} {K : Set (DomainSpace k)}
    (hK : IsCompact K) (hF : ContinuousOn F (s ×ˢ univ))
    (hsupp : ∀ t ∈ s, ∀ x ∉ K, F (t, x) = 0) :
    ContinuousOn (fun t => ∫ x : DomainSpace k, F (t, x)) s := by
  exact continuousOn_integral_of_compact_support hK hF
    (fun t x ht hx => hsupp t ht x hx)

/-- A time derivative vanishes outside the uniform spatial support at every
interior time. -/
theorem derivative_eq_zero_outside {F G : ℝ × DomainSpace k → E} {a b : ℝ} {K : Set (DomainSpace k)}
    (hsupp : ∀ t ∈ Ioo a b, ∀ x ∉ K, F (t, x) = 0)
    (hderiv : ∀ t ∈ Ioo a b, ∀ x : DomainSpace k,
      HasDerivAt (fun r => F (r, x)) (G (t, x)) t)
    {t : ℝ} (ht : t ∈ Ioo a b) {x : DomainSpace k} (hx : x ∉ K) :
    G (t, x) = 0 := by
  apply (hderiv t ht x).unique
  apply (hasDerivAt_const t (0 : E)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  exact hsupp r hr x hx

/-- Differentiation under the ordinary spatial integral. Joint continuity of
the field and its time derivative is needed only at interior times. -/
theorem hasDerivAt_integral {F G : ℝ × DomainSpace k → E} {a b t : ℝ} {K : Set (DomainSpace k)}
    (hK : IsCompact K) (hF : ContinuousOn F (Ioo a b ×ˢ univ))
    (hG : ContinuousOn G (Ioo a b ×ˢ univ))
    (hsupp : ∀ r ∈ Ioo a b, ∀ x ∉ K, F (r, x) = 0)
    (hderiv : ∀ r ∈ Ioo a b, ∀ x : DomainSpace k,
      HasDerivAt (fun q => F (q, x)) (G (r, x)) r)
    (ht : t ∈ Ioo a b) :
    HasDerivAt (fun r => ∫ x : DomainSpace k, F (r, x))
      (∫ x : DomainSpace k, G (t, x)) t := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds ht.1 ht.2)
  have hhalf : 0 < ε / 2 := half_pos hε
  have hclosed : Metric.closedBall t (ε / 2) ⊆ Ioo a b :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hsmall : Metric.ball t (ε / 2) ⊆ Ioo a b :=
    Metric.ball_subset_closedBall.trans hclosed
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t (ε / 2)).prod hK).exists_bound_of_continuousOn
    (hG.mono (Set.prod_mono hclosed (subset_univ K)))
  have hbound : ∀ᵐ x ∂(volume.restrict K),
      ∀ r ∈ Metric.ball t (ε / 2), ‖G (r, x)‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    intro r hr
    exact hC (r, x) ⟨Metric.ball_subset_closedBall hr, hx⟩
  have hrestricted := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r (x : DomainSpace k) => F (r, x)) (F' := fun r x => G (r, x))
    (μ := volume.restrict K) (bound := fun _ => C) (Metric.ball_mem_nhds t hhalf)
    (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      exact (continuous_slice hF hr).aestronglyMeasurable)
    ((continuous_slice hF ht).continuousOn.integrableOn_compact hK)
    ((continuous_slice hG ht).aestronglyMeasurable)
    hbound (integrableOn_const (C := C) hK.measure_ne_top)
    (Filter.Eventually.of_forall (fun x r hr => hderiv r (hsmall hr) x))).2
  have hGintegral : (∫ x in K, G (t, x)) = ∫ x : DomainSpace k, G (t, x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => derivative_eq_zero_outside hsupp hderiv ht hx)
  rw [hGintegral] at hrestricted
  apply hrestricted.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hsupp r hr x hx)).symm

/-- The time derivative of a jointly C¹ field at an interior time is the
full derivative evaluated on the time direction. -/
theorem hasDerivAt_time_of_contDiffOn {F : ℝ × DomainSpace k → E} {a b t : ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc a b ×ˢ univ))
    (ht : t ∈ Ioo a b) (x : DomainSpace k) :
    HasDerivAt (fun r => F (r, x)) (fderiv ℝ F (t, x) (1, 0)) t := by
  have hmem : (t, x) ∈ Ioo a b ×ˢ (univ : Set (DomainSpace k)) := ⟨ht, mem_univ _⟩
  have hopen : IsOpen (Ioo a b ×ˢ (univ : Set (DomainSpace k))) := isOpen_Ioo.prod isOpen_univ
  have hF' : ContDiffOn ℝ 1 F (Ioo a b ×ˢ univ) :=
    hF.mono (Set.prod_mono Ioo_subset_Icc_self (Subset.refl _))
  have hdiff : DifferentiableAt ℝ F (t, x) :=
    (hF'.differentiableOn (by norm_num) _ hmem).differentiableAt (hopen.mem_nhds hmem)
  simpa only [Function.comp_def, id_eq] using hdiff.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

/-- The time component of the full derivative is jointly continuous in the
interior of the time slab. -/
theorem continuousOn_timeFDeriv_of_contDiffOn {F : ℝ × DomainSpace k → E} {a b : ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc a b ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × DomainSpace k => fderiv ℝ F p (1, 0))
      (Ioo a b ×ˢ univ) := by
  have hopen : IsOpen (Ioo a b ×ˢ (univ : Set (DomainSpace k))) := isOpen_Ioo.prod isOpen_univ
  have hF' : ContDiffOn ℝ 1 F (Ioo a b ×ˢ univ) :=
    hF.mono (Set.prod_mono Ioo_subset_Icc_self (Subset.refl _))
  exact (hF'.continuousOn_fderiv_of_isOpen hopen (by norm_num)).clm_apply continuousOn_const

/-- The ordinary one-dimensional time derivative of a jointly C¹ field is
jointly continuous at interior times. -/
theorem continuousOn_timeDeriv_of_contDiffOn {F : ℝ × DomainSpace k → E} {a b : ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc a b ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × DomainSpace k => deriv (fun r => F (r, p.2)) p.1)
      (Ioo a b ×ˢ univ) := by
  apply (continuousOn_timeFDeriv_of_contDiffOn hF).congr
  intro p hp
  exact (hasDerivAt_time_of_contDiffOn hF hp.1 p.2).deriv

/-- At interior times, the derivative of the ordinary spatial integral is
the integral of the ordinary time derivative. -/
theorem hasDerivAt_integral_of_contDiffOn {F : ℝ × DomainSpace k → E}
    {a b t : ℝ} {K : Set (DomainSpace k)} (hK : IsCompact K)
    (hF : ContDiffOn ℝ 1 F (Icc a b ×ˢ univ))
    (hsupp : ∀ r ∈ Icc a b, ∀ x ∉ K, F (r, x) = 0)
    (ht : t ∈ Ioo a b) :
    HasDerivAt (fun r => ∫ x : DomainSpace k, F (r, x))
      (∫ x : DomainSpace k, deriv (fun r => F (r, x)) t) t := by
  apply hasDerivAt_integral hK
    (hF.continuousOn.mono (Set.prod_mono Ioo_subset_Icc_self (Subset.refl _)))
    (continuousOn_timeDeriv_of_contDiffOn hF)
    (fun r hr x hx => hsupp r (Ioo_subset_Icc_self hr) x hx) _ ht
  intro r hr x
  exact (hasDerivAt_time_of_contDiffOn hF hr x).differentiableAt.hasDerivAt

/-- A convenient form of differentiation under the spatial integral in which
the derivative is supplied pointwise only at the time being considered. -/
theorem hasDerivAt_integral_of_contDiffOn_of_hasDerivAt
    {F : ℝ × DomainSpace k → E} {G : DomainSpace k → E} {a b t : ℝ} {K : Set (DomainSpace k)}
    (hK : IsCompact K) (hF : ContDiffOn ℝ 1 F (Icc a b ×ˢ univ))
    (hsupp : ∀ r ∈ Icc a b, ∀ x ∉ K, F (r, x) = 0)
    (ht : t ∈ Ioo a b)
    (hderiv : ∀ x : DomainSpace k, HasDerivAt (fun r => F (r, x)) (G x) t) :
    HasDerivAt (fun r => ∫ x : DomainSpace k, F (r, x)) (∫ x : DomainSpace k, G x) t := by
  have h := hasDerivAt_integral_of_contDiffOn hK hF hsupp ht
  have heq : (∫ x : DomainSpace k, deriv (fun r => F (r, x)) t) = ∫ x : DomainSpace k, G x :=
    integral_congr_ae (Filter.Eventually.of_forall (fun x => (hderiv x).deriv))
  rwa [heq] at h


theorem compact_inner_left {f g : DomainSpace k → DomainSpace k} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => ⟪f x, g x⟫_ℝ) := by
  apply hf.mono
  intro x hx
  contrapose! hx
  simp only [mem_support, not_not] at hx ⊢
  rw [hx, inner_zero_left]

theorem compact_norm_sq {f : DomainSpace k → DomainSpace k} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => ‖f x‖ ^ 2) := by
  exact hf.comp_left (g := fun v : DomainSpace k => ‖v‖ ^ 2) (by simp)

theorem integrable_norm_sq {f : DomainSpace k → DomainSpace k} (hf : Continuous f)
    (hcf : HasCompactSupport f) : Integrable (fun x => ‖f x‖ ^ 2) :=
  (hf.norm.pow 2).integrable_of_hasCompactSupport (compact_norm_sq hcf)

theorem integrable_inner_left {f g : DomainSpace k → DomainSpace k} (hf : Continuous f)
    (hg : Continuous g) (hcf : HasCompactSupport f) :
    Integrable (fun x => ⟪f x, g x⟫_ℝ) :=
  (hf.inner hg).integrable_of_hasCompactSupport (compact_inner_left hcf)

theorem compact_partial {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : DomainSpace k → V} (hf : HasCompactSupport f) (i : Fin (k + 1)) :
    HasCompactSupport (spatialPartial i f) :=
  hf.fderiv_apply ℝ (coordinateVector i)

theorem integral_partial_eq_zero {f : DomainSpace k → ℝ} (hf : ContDiff ℝ ∞ f)
    (hcf : HasCompactSupport f) (i : Fin (k + 1)) :
    (∫ x, spatialPartial i f x) = 0 := by
  have hi : Integrable (spatialPartial i f) :=
    (spatial_partial_contDiff hf i).continuous.integrable_of_hasCompactSupport
    (compact_partial hcf i)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : DomainSpace k => (1 : ℝ)) (g := f) (v := coordinateVector i)
    (by simp)
    (by simpa only [spatialPartial, one_mul] using! hi)
    (by simpa only [one_mul] using hf.continuous.integrable_of_hasCompactSupport hcf)
    (fun x _ => differentiableAt_const (1 : ℝ)) (fun x _ => hf.differentiable (by simp) x)
  simpa [spatialPartial] using h

theorem integral_mul_partial {f g : DomainSpace k → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hcf : HasCompactSupport f) (i : Fin (k + 1)) :
    (∫ x, f x * spatialPartial i g x) =
      -(∫ x, g x * spatialPartial i f x) := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := f) (g := g) (v := coordinateVector i)
    (((spatial_partial_contDiff hf i).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (compact_partial hcf i).mul_right)
    ((hf.continuous.mul (spatial_partial_contDiff hg i).continuous).integrable_of_hasCompactSupport
      hcf.mul_right)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hcf.mul_right)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)
  simpa only [spatialPartial, mul_comm] using h

theorem integral_fderiv_apply {f : DomainSpace k → ℝ} {v : DomainSpace k → DomainSpace k}
    (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v) (hcf : HasCompactSupport f) :
    (∫ x, fderiv ℝ f x (v x)) =
      -(∫ x, f x * ∑ i : Fin (k + 1), spatialPartial i v x i) := by
  have hleft : (fun x => fderiv ℝ f x (v x)) =
      (fun x => ∑ i : Fin (k + 1), v x i * spatialPartial i f x) := by
    funext x
    exact fderiv_apply_eq_sum f x (v x)
  have hright : (fun x => f x * ∑ i : Fin (k + 1), spatialPartial i v x i) =
      (fun x => ∑ i : Fin (k + 1), f x * spatialPartial i v x i) := by
    funext x
    exact Finset.mul_sum _ _ _
  have hIl (i : Fin (k + 1)) : Integrable (fun x => v x i * spatialPartial i f x) :=
    ((component_contDiff hv i).continuous.mul (spatial_partial_contDiff hf i).continuous).integrable_of_hasCompactSupport
      (compact_partial hcf i).mul_left
  have hIr (i : Fin (k + 1)) : Integrable (fun x => f x * spatialPartial i v x i) :=
    (hf.continuous.mul (component_contDiff (spatial_partial_contDiff hv i) i).continuous).integrable_of_hasCompactSupport
      hcf.mul_right
  rw [hleft, hright, integral_finsetSum _ (fun i _ => hIl i),
    integral_finsetSum _ (fun i _ => hIr i), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := integral_mul_partial hf (component_contDiff hv i) hcf i
  simpa only [spatialPartial, fderiv_component hv, neg_neg] using congrArg Neg.neg h.symm

theorem integral_fderiv_apply_zero {f : DomainSpace k → ℝ} {v : DomainSpace k → DomainSpace k}
    (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v) (hcf : HasCompactSupport f)
    (hdiv : ∀ x, (∑ i : Fin (k + 1), spatialPartial i v x i) = 0) :
    (∫ x, fderiv ℝ f x (v x)) = 0 := by
  rw [integral_fderiv_apply hf hv hcf]
  simp only [hdiv, mul_zero, integral_zero, neg_zero]

/-- Divergence-free transport contributes zero to the whole-space energy. -/
theorem integral_transport_energy_zero {w v : DomainSpace k → DomainSpace k}
    (hw : ContDiff ℝ ∞ w) (hv : ContDiff ℝ ∞ v) (hcw : HasCompactSupport w)
    (hdiv : ∀ x, (∑ i : Fin (k + 1), spatialPartial i v x i) = 0) :
    (∫ x, ⟪w x, fderiv ℝ w x (v x)⟫_ℝ) = 0 := by
  have h := integral_fderiv_apply_zero (hw.norm_sq ℝ) hv (compact_norm_sq hcw) hdiv
  have hfun : (fun x => fderiv ℝ (fun y => ‖w y‖ ^ 2) x (v x)) =
      (fun x => 2 * ⟪w x, fderiv ℝ w x (v x)⟫_ℝ) := by
    funext x
    exact fderiv_normsq hw x (v x)
  rw [hfun, integral_const_mul] at h
  linarith

theorem integral_inner_partial {f g : DomainSpace k → DomainSpace k}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hcf : HasCompactSupport f) (i : Fin (k + 1)) :
    (∫ x, ⟪f x, spatialPartial i g x⟫_ℝ) =
      -(∫ x, ⟪spatialPartial i f x, g x⟫_ℝ) := by
  have h := integral_partial_eq_zero (hf.inner ℝ hg) (compact_inner_left hcf) i
  have hfun : spatialPartial i (fun x => ⟪f x, g x⟫_ℝ) =
      (fun x => ⟪f x, spatialPartial i g x⟫_ℝ + ⟪spatialPartial i f x, g x⟫_ℝ) := by
    funext x
    exact fderiv_inner hf hg x (coordinateVector i)
  rw [hfun] at h
  dsimp only [spatialPartial] at h ⊢
  rw [integral_add (integrable_inner_left hf.continuous
      (spatial_partial_contDiff hg i).continuous hcf)
    (integrable_inner_left (spatial_partial_contDiff hf i).continuous hg.continuous
      (compact_partial hcf i))] at h
  exact eq_neg_of_add_eq_zero_left h

theorem integral_laplacian_energy {u : Velocity k} {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x : DomainSpace k => u (t, x)))
    (hcu : HasCompactSupport (fun x : DomainSpace k => u (t, x))) :
    (∫ x, ⟪u (t, x), spatialLaplacian u t x⟫_ℝ) =
      -(∑ i : Fin (k + 1), ∫ x, ‖spatialPartial i (fun y => u (t, y)) x‖ ^ 2) := by
  have hsum : (∫ x, ⟪u (t, x), spatialLaplacian u t x⟫_ℝ) =
      ∑ i : Fin (k + 1), ∫ x, ⟪u (t, x),
        spatialPartial i (spatialPartial i (fun y => u (t, y))) x⟫_ℝ := by
    simp only [spatialLaplacian, inner_sum]
    exact integral_finsetSum _ (fun i _ => integrable_inner_left hu.continuous
      (spatial_partial_contDiff (spatial_partial_contDiff hu i) i).continuous hcu)
  rw [hsum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [spatialPartial, real_inner_self_eq_norm_sq] using!
    integral_inner_partial hu (spatial_partial_contDiff hu i) hcu i


end AttackOnStokes.Bridges.CompactPrefix
