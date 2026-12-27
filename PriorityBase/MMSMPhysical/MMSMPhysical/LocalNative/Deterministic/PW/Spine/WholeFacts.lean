import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Liouville
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Origin

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Set Filter FourierTransform
open scoped ENNReal Interval ContDiff Topology InnerProductSpace FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic.PW
variable {d : ℕ} {ν H R : ℝ} {a : Euclidean.Datum d}
  {u : Euclidean.Velocity d} {p : Euclidean.Pressure d}
local notation "X" => Euclidean.Space d

/-- Orthogonality follows by decoding the smooth rate. This direction
uses the single-slice lift, with no regularity of an evolution in time. -/
theorem transverse (hd : 2 ≤ d) (hν : 0 < ν)
    (v : Euclidean.Field d) (hv : RegularSlice v)
    (χ : X → ℝ) (hχ : ContDiff ℝ ∞ χ) (kχ : HasCompactSupport χ)
    (cg : Continuous (Euclidean.gradient χ)) (kg : HasCompactSupport (Euclidean.gradient χ)) :
    (∫ x, ⟪snapshotForce ν v x, Euclidean.gradient χ x⟫_ℝ) = 0 := by
  let μ : MMSM.RealViscosity := ⟨ν,hν⟩
  have hj := energyJets hv
  have hx := Competitors.lift_core hd hv hj
  obtain ⟨w,hw,he⟩ := Competitors.static_rate hd μ hx
  have fw := native_angularForce hd μ _ hx _ hw he
  rw [Competitors.lift_decode hd hv hj] at fw
  change wholeVelocity w = snapshotForce ν v at fw
  rw [← fw]
  have hr := core_regular hd hw
  have h₂ := (JetAnalysis.decoded hr).mem
  exact (energyJets hr).pressure hr.smooth h₂ hr.div hχ
    (hχ.continuous.memLp_of_hasCompactSupport kχ) (cg.memLp_of_hasCompactSupport kg)

private theorem gradient_cont {q : X → ℝ} (h : ContDiff ℝ ∞ q) :
    Continuous (Euclidean.gradient q) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
  apply continuous_pi
  intro i
  exact (h.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem compact_inner_int {v g : Euclidean.Field d} (cv : Continuous v)
    (cg : Continuous g) (kg : HasCompactSupport g) :
    Integrable (fun x => ⟪v x, g x⟫_ℝ) volume := by
  obtain ⟨C,hC⟩ := kg.exists_bound_of_continuousOn cv.continuousOn
  apply ((cg.integrable_of_hasCompactSupport kg).norm.const_mul C).mono'
    (cv.inner cg).aestronglyMeasurable
  exact .of_forall fun x => by
    by_cases hx : x ∈ tsupport g
    · exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))
    · simp [image_eq_zero_of_notMem_tsupport hx]


/-- Every fixed compact gradient test annihilates the time derivative.
The derivative is never assumed to lie in L². -/
theorem derivative_against_gradient (hH : 0 < H)
    (sol : Euclidean.Evolution ν a u p (ENNReal.ofReal H))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) H)
    {χ : X → ℝ} (hχ : ContDiff ℝ ∞ χ) (kχ : HasCompactSupport χ)
    (cg : Continuous (Euclidean.gradient χ)) (kg : HasCompactSupport (Euclidean.gradient χ)) :
    (∫ x, ⟪derivWithin (fun s => u s x) (Ici 0) t, Euclidean.gradient χ x⟫_ℝ) = 0 := by
  have he : tested u (Euclidean.gradient χ) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have ha : s ∈ Ico (0 : ℝ) H := ⟨hs.1.le,hs.2⟩
    exact (slice hH sol s ha).jets.pressure (smooth_velocity hH sol ha) (velocity_mem hH sol ha)
      (sol.solenoidal s (active_of_time hH ha)) hχ
      (hχ.continuous.memLp_of_hasCompactSupport kχ) (cg.memLp_of_hasCompactSupport kg)
  exact (tested_derivative hH sol cg kg ht).unique
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq he)

theorem harmonic (hd : 2 ≤ d) (hν : 0 < ν) (hH : 0 < H)
    (sol : Euclidean.Evolution ν a u p (ENNReal.ofReal H))
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) H) (φ : Euclidean.Field d)
    (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ) :
    (∫ x, ⟪Euclidean.gradient (p t) x - Euclidean.gradient (recoveredPressure u t) x,
      Euclidean.laplacian φ x⟫_ℝ) = 0 := by
  obtain ⟨χ,hχ,kχ,cg,kg,hgreen⟩ := gradientTest d φ hφ kφ
  have ha : t ∈ Ico (0 : ℝ) H := ⟨ht.1.le,ht.2⟩
  have b := slice hH sol t ha
  have hp : ContDiff ℝ ∞ (p t) := sol.pressure_smooth.comp_contDiff
    (show ContDiff ℝ ∞ (fun x : X => (t,x)) from contDiff_const.prodMk contDiff_id)
    (fun _ => active_of_time hH ha)
  rw [hgreen _ _ hp b.spatial]
  let g := Euclidean.gradient χ
  let w : Euclidean.Field d := fun x =>
    Euclidean.gradient (p t) x - Euclidean.gradient (recoveredPressure u t) x
  have hw : Integrable (fun x => ⟪w x, g x⟫_ℝ) volume :=
    compact_inner_int ((gradient_cont hp).sub (gradient_cont b.spatial)) cg kg
  have hf : Integrable (fun x => ⟪forceClass ν H u t x, g x⟫_ℝ) volume := by
    have h₁ := Lp.memLp (forceClass ν H u t)
    have h₂ : MemLp g 2 volume := cg.memLp_of_hasCompactSupport kg
    exact (h₁.norm.integrable_mul h₂.norm).mono'
      (h₁.aestronglyMeasurable.inner h₂.aestronglyMeasurable)
      (.of_forall fun x => norm_inner_le_norm _ _)
  have he : (forceClass ν H u t) =ᵐ[volume] snapshotForce ν (u t) :=
    b.force_ae ν ha (smooth_velocity hH sol ha)
  have hz : (∫ x, ⟪forceClass ν H u t x, g x⟫_ℝ) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) (transverse hd hν _ (regularSlice hH sol ha) χ hχ kχ cg kg)
    filter_upwards [he] with x hx
    exact congrArg (fun y : X => ⟪y,g x⟫_ℝ) hx
  have hdiff : (∫ x, ⟪forceClass ν H u t x, g x⟫_ℝ) - (∫ x, ⟪w x,g x⟫_ℝ) = 0 := by
    rw [← integral_sub hf hw]
    refine Eq.trans (integral_congr_ae ?_)
      (derivative_against_gradient hH sol ht hχ kχ cg kg)
    filter_upwards [he] with x hx
    change ⟪forceClass ν H u t x, g x⟫_ℝ - ⟪w x,g x⟫_ℝ =
      ⟪derivWithin (fun s => u s x) (Ici 0) t,g x⟫_ℝ
    rw [← inner_sub_left,hx]
    apply congrArg (fun y : X => ⟪y,g x⟫_ℝ)
    unfold snapshotForce w
    rw [← sol.equation t (active_of_time hH ha) x]
    unfold advect snapshotPressure recoveredPressure
    abel
  exact (sub_eq_zero.mp hdiff).symm.trans hz

/-- W02–W06 for arbitrary physical data, with no restriction to a Schwartz input. -/
theorem wholeEstimates (hd : 2 ≤ d) (hν : 0 < ν) (hH : 0 < H)
    (sol : Euclidean.Evolution ν a u p (ENNReal.ofReal H)) :
    WholeEstimates ν H u p where
  slices := slice hH sol
  harmonic := harmonic hd hν hH sol
  bounded := fun _ hR => ForceControl.bounded hd ⟨ν,hν⟩ sol hR
  force_continuous := ForceControl.continuous_force hd ⟨ν,hν⟩ sol
  origin := origin hd ⟨ν,hν⟩ hH sol

theorem wholeFacts : WholeFacts where
  dense := by
    intro d hd
    exact CompactTests.dense (scalarLiouville hd)
  estimates := by
    intro d hd ν H hν hH a u p sol
    exact wholeEstimates hd hν hH sol

end MMSMPhysical.LocalNative.Deterministic.PW
end
