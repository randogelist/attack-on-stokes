import MMSMPhysical.LocalNative.Deterministic.Spine.WholeSlices
import Mathlib.Tactic.Abel

/-!
D05. Assemble the two whole-space fields from ordinary analytic inputs.
The test class is the range of the Laplacian on compact smooth vectors.
Only the scalar time trace at the spatial origin is needed to upgrade
the recovered pressure from spatial to joint smoothness.
-/

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Set Filter FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000

namespace MMSMPhysical.LocalNative.Deterministic
variable {d : ℕ} {ν H : ℝ} {a : Euclidean.Datum d}
  {u : Euclidean.Velocity d} {p : Euclidean.Pressure d}
local notation "X" => Euclidean.Space d

def laplaceTests (d : ℕ) : Set (PhysicalL2 d) :=
  {z | ∃ φ : Euclidean.Field d, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    Continuous (Euclidean.laplacian φ) ∧ HasCompactSupport (Euclidean.laplacian φ) ∧
    z =ᵐ[volume] Euclidean.laplacian φ}

/-- Spatial and temporal estimates that remain to be supplied by the
whole-space Fourier construction. All pressure tests here are local. -/
structure WholeEstimates (ν H : ℝ) (u : Euclidean.Velocity d) (p : Euclidean.Pressure d) :
    Prop where
  slices : ∀ t ∈ Ico (0 : ℝ) H, SliceBounds u t
  harmonic : ∀ t ∈ Ioo (0 : ℝ) H, ∀ φ : Euclidean.Field d,
    ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, ⟪Euclidean.gradient (p t) x - Euclidean.gradient (recoveredPressure u t) x,
      Euclidean.laplacian φ x⟫_ℝ) = 0
  bounded : ∀ R ∈ Ioo (0 : ℝ) H, ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Icc (0 : ℝ) R, ‖forceClass ν H u t‖ ≤ C
  force_continuous : ContinuousOn (classOn H u) (Ico 0 H) →
    ContinuousOn (forceClass ν H u) (Ico 0 H)
  origin : (∀ t ∈ Ico (0 : ℝ) H,
      HasDerivWithinAt (classOn H u) (forceClass ν H u t) (Ici 0) t) →
    ContDiffOn ℝ ∞ (fun t => recoveredPressure u t 0) (Ico 0 H)

structure WholeFacts : Prop where
  dense : ∀ {d : ℕ}, 2 ≤ d → Dense (laplaceTests d)
  estimates : ∀ {d : ℕ}, 2 ≤ d → ∀ {ν H : ℝ}, 0 < ν → 0 < H →
    ∀ {a : Euclidean.Datum d} {u : Euclidean.Velocity d} {p : Euclidean.Pressure d},
    Euclidean.Evolution ν a u p (ENNReal.ofReal H) → WholeEstimates ν H u p

private theorem gradient_cont {q : X → ℝ} (h : ContDiff ℝ ∞ q) :
    Continuous (Euclidean.gradient q) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
  apply continuous_pi
  intro i
  exact (h.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem smooth_pressure (hH : 0 < H)
    (sol : Euclidean.Evolution ν a u p (ENNReal.ofReal H))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) H) : ContDiff ℝ ∞ (p t) :=
  sol.pressure_smooth.comp_contDiff
    (show ContDiff ℝ ∞ (fun x : X => (t,x)) from contDiff_const.prodMk contDiff_id)
    (fun _ => active_of_time hH ht)

private theorem paired {v w : PhysicalL2 d} {f g : Euclidean.Field d}
    (hv : v =ᵐ[volume] f) (hw : w =ᵐ[volume] g) :
    ⟪v, w⟫_ℝ = ∫ x, ⟪f x, g x⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv, hw] with x hx hy
  rw [hx, hy]

private theorem gradient_error (hH : 0 < H)
    (sol : Euclidean.Evolution ν a u p (ENNReal.ofReal H))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) H) (b : SliceBounds u t) :
    forceClass ν H u t =ᵐ[volume] fun x =>
      derivWithin (fun s => u s x) (Ici 0) t +
      (Euclidean.gradient (p t) x - Euclidean.gradient (recoveredPressure u t) x) := by
  filter_upwards [b.force_ae ν ht (smooth_velocity hH sol ht)] with x hx
  rw [hx, ← sol.equation t (active_of_time hH ht) x]
  unfold advect
  abel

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

namespace WholeEstimates

theorem weakTrace (e : WholeEstimates ν H u p) (hH : 0 < H)
    (sol : Euclidean.Evolution ν a u p (ENNReal.ofReal H))
    (hd : Dense (laplaceTests d)) :
    WeakTrace (classOn H u) (forceClass ν H u) H (laplaceTests d) := by
  have pair {z : PhysicalL2 d} {g : Euclidean.Field d} (hz : z =ᵐ[volume] g) :
      EqOn (fun s => ⟪classOn H u s, z⟫_ℝ) (tested u g) (Ico 0 H) :=
    fun _ hs => paired (classOn_ae (v := u) hs (velocity_mem hH sol hs)) hz
  refine ⟨hd, e.bounded, ?_, ?_⟩
  · rintro z ⟨φ, -, -, cg, kg, hz⟩
    exact (tested_continuous hH sol cg kg).congr (pair hz)
  · rintro z ⟨φ, hφ, kφ, cg, kg, hz⟩ t ht
    have ht' : t ∈ Ico (0 : ℝ) H := ⟨ht.1.le, ht.2⟩
    let g := Euclidean.laplacian φ
    let w : Euclidean.Field d := fun x =>
      Euclidean.gradient (p t) x - Euclidean.gradient (recoveredPressure u t) x
    have cw : Continuous w := (gradient_cont (smooth_pressure hH sol ht')).sub
      (gradient_cont (e.slices t ht').spatial)
    have hw := compact_inner_int cw cg kg
    have hf : Integrable (fun x => ⟪forceClass ν H u t x, g x⟫_ℝ) volume := by
      have ha := Lp.memLp (forceClass ν H u t)
      have hb : MemLp g 2 volume := cg.memLp_of_hasCompactSupport kg
      exact (ha.norm.integrable_mul hb.norm).mono'
        (ha.aestronglyMeasurable.inner hb.aestronglyMeasurable)
        (.of_forall fun x => norm_inner_le_norm _ _)
    have hr : ⟪forceClass ν H u t, z⟫_ℝ =
        ∫ x, ⟪derivWithin (fun s => u s x) (Ici 0) t, g x⟫_ℝ := by
      have hi : (∫ x, ⟪w x, g x⟫_ℝ) = 0 := e.harmonic t ht φ hφ kφ
      calc
        _ = (∫ x, ⟪forceClass ν H u t x, g x⟫_ℝ) - ∫ x, ⟪w x, g x⟫_ℝ := by
          rw [hi, sub_zero]
          exact paired (Filter.EventuallyEq.rfl) hz
        _ = _ := by
          rw [← integral_sub hf hw]
          apply integral_congr_ae
          filter_upwards [gradient_error hH sol ht' (e.slices t ht')] with x hx
          dsimp only [w]
          rw [hx, inner_add_left, add_sub_cancel_right]
    rw [hr]
    apply (tested_derivative hH sol cg kg ht).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact pair hz ⟨hs.1.le, hs.2⟩

theorem strong (e : WholeEstimates ν H u p) (hH : 0 < H)
    (sol : Euclidean.Evolution ν a u p (ENNReal.ofReal H))
    (hd : Dense (laplaceTests d)) :
    ∀ t ∈ Ico (0 : ℝ) H,
      HasDerivWithinAt (classOn H u) (forceClass ν H u t) (Ici 0) t := by
  have h := e.weakTrace hH sol hd
  exact fun _ ht => h.derivativeWithin (e.force_continuous h.continuous) ht

theorem time_ae (e : WholeEstimates ν H u p) (hH : 0 < H)
    (sol : Euclidean.Evolution ν a u p (ENNReal.ofReal H))
    (hd : Dense (laplaceTests d)) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) H) :
    forceClass ν H u t =ᵐ[volume] fun x => derivWithin (fun s => u s x) (Ici 0) t :=
  derivative_ae hH sol (fun _ hs => classOn_ae (v := u) hs (velocity_mem hH sol hs))
    ht (e.strong hH sol hd t ht)

theorem gradients (e : WholeEstimates ν H u p) (hH : 0 < H)
    (sol : Euclidean.Evolution ν a u p (ENNReal.ofReal H))
    (hd : Dense (laplaceTests d)) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) H) :
    Euclidean.gradient (p t) = Euclidean.gradient (recoveredPressure u t) := by
  have hae : Euclidean.gradient (p t) =ᵐ[volume] Euclidean.gradient (recoveredPressure u t) := by
    filter_upwards [gradient_error hH sol ht (e.slices t ht), e.time_ae hH sol hd ht]
      with x hx he
    rw [he] at hx
    let v := derivWithin (fun s => u s x) (Ici 0) t
    have hcancel : v + (Euclidean.gradient (p t) x -
        Euclidean.gradient (recoveredPressure u t) x) = v + 0 :=
      hx.symm.trans (add_zero v).symm
    exact sub_eq_zero.mp (add_left_cancel hcancel)
  exact Measure.eq_of_ae_eq hae (gradient_cont (smooth_pressure hH sol ht))
    (gradient_cont (e.slices t ht).spatial)

/-- Equal gradients determine a smooth pressure up to its offset at the origin. -/
theorem gauge_identity {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : Euclidean.gradient f = Euclidean.gradient g) :
    g = fun x => f x + (g 0 - f 0) := by
  have hshift : Differentiable ℝ (fun x => f x + (g 0 - f 0)) :=
    (hf.differentiable (by simp)).add (differentiable_const (g 0 - f 0))
  refine eq_of_fderiv_eq (hg.differentiable (by simp)) hshift ?_ (0 : X) ?_
  · intro x
    rw [fderiv_add_const]
    apply ContinuousLinearMap.ext
    intro y
    have split : (∑ i : Fin d, y i • Euclidean.basis i) = y := by
      ext k
      change (PiLp.proj 2 (fun _ : Fin d => ℝ) k : X →L[ℝ] ℝ)
        (∑ i : Fin d, y i • Euclidean.basis i) = y k
      rw [map_sum]
      simp [Euclidean.basis]
    rw [← split, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, map_smul]
    exact congrArg (fun z : X => y i • z i) (congrFun he.symm x)
  · change g 0 = f 0 + (g 0 - f 0)
    ring

theorem pressure_smooth (e : WholeEstimates ν H u p) (hH : 0 < H)
    (sol : Euclidean.Evolution ν a u p (ENNReal.ofReal H))
    (hd : Dense (laplaceTests d)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => recoveredPressure u z.1 z.2)
      {z | Euclidean.Active (ENNReal.ofReal H) z.1} := by
  let S := {z : ℝ × X | Euclidean.Active (ENNReal.ofReal H) z.1}
  have hm : MapsTo Prod.fst S (Ico 0 H) :=
    fun _ hz => ⟨hz.1, (ENNReal.ofReal_lt_ofReal_iff hH).mp hz.2⟩
  have ho : ContDiffOn ℝ ∞ (fun z : ℝ × X => recoveredPressure u z.1 0) S :=
    (e.origin (e.strong hH sol hd)).comp contDiff_fst.contDiffOn hm
  have hp : ContDiffOn ℝ ∞ (fun z : ℝ × X => p z.1 0) S :=
    sol.pressure_smooth.comp (contDiff_fst.prodMk contDiff_const).contDiffOn
      (fun _ hz => hz)
  apply (sol.pressure_smooth.add (ho.sub hp)).congr
  intro z hz
  exact congrFun (gauge_identity (smooth_pressure hH sol (hm hz))
    (e.slices _ (hm hz)).spatial (e.gradients hH sol hd (hm hz))) z.2

def kinetic (e : WholeEstimates ν H u p) (hH : 0 < H)
    (sol : Euclidean.Evolution ν a u p (ENNReal.ofReal H))
    (hd : Dense (laplaceTests d)) : KineticCalculus u p H where
  U := classOn H u
  D := forceClass ν H u
  L := diffusionClass H u
  B := transportClass H u
  G := gradientClass H u
  velocity := fun _ ht => classOn_ae ht (velocity_mem hH sol ht)
  continuous := (e.weakTrace hH sol hd).continuous
  derivative := fun t ht =>
    (e.strong hH sol hd t ⟨ht.1.le, ht.2⟩).hasDerivAt (Ici_mem_nhds ht.1)
  time := fun _ ht => e.time_ae hH sol hd ⟨ht.1.le, ht.2⟩
  laplacian := fun t ht => classOn_ae (v := fun s => Euclidean.laplacian (u s))
    ⟨ht.1.le, ht.2⟩ (e.slices t ⟨ht.1.le, ht.2⟩).jets.lap_mem
  transport := fun t ht => classOn_ae (v := fun s => advect (u s)) ⟨ht.1.le, ht.2⟩
    ((e.slices t ⟨ht.1.le, ht.2⟩).jets.advect_mem (smooth_velocity hH sol ⟨ht.1.le, ht.2⟩))
  pressure := by
    intro t ht
    have ht' : t ∈ Ico (0 : ℝ) H := ⟨ht.1.le, ht.2⟩
    rw [e.gradients hH sol hd ht']
    exact classOn_ae (v := fun s => Euclidean.gradient (recoveredPressure u s))
      ht' (e.slices t ht').gradient
  diffusion_work := by
    intro t ht
    have hs : t ∈ Ico (0 : ℝ) H := ⟨ht.1.le, ht.2⟩
    have j := (e.slices t hs).jets
    have hu := velocity_mem hH sol hs
    unfold diffusionClass
    rw [paired (classOn_ae (v := u) hs hu) (classOn_ae
      (v := fun s => Euclidean.laplacian (u s)) hs j.lap_mem)]
    exact j.diffusion (smooth_velocity hH sol hs) hu
  transport_work := by
    intro t ht
    have hs : t ∈ Ico (0 : ℝ) H := ⟨ht.1.le, ht.2⟩
    have j := (e.slices t hs).jets
    have hu := velocity_mem hH sol hs
    have hc := smooth_velocity hH sol hs
    unfold transportClass
    rw [paired (classOn_ae (v := u) hs hu) (classOn_ae
      (v := fun s => advect (u s)) hs (j.advect_mem hc))]
    exact j.transport hc hu (sol.solenoidal t (active_of_time hH hs))
  pressure_work := by
    intro t ht
    have hs : t ∈ Ico (0 : ℝ) H := ⟨ht.1.le, ht.2⟩
    have b := e.slices t hs
    have hu := velocity_mem hH sol hs
    unfold gradientClass
    rw [paired (classOn_ae (v := u) hs hu) (classOn_ae
      (v := fun s => Euclidean.gradient (recoveredPressure u s)) hs b.gradient)]
    exact b.jets.pressure (smooth_velocity hH sol hs) hu
      (sol.solenoidal t (active_of_time hH hs)) b.spatial b.pressure_mem b.gradient

end WholeEstimates

def wholeCalculus (h : WholeFacts) : WholeCalculus where
  reconstruction := by
    intro d hd ν H hν hH a u p sol
    have e := h.estimates hd hν hH sol
    refine ⟨e.pressure_smooth hH sol (h.dense hd), ?_⟩
    intro t ht
    refine ⟨(e.slices t ht).integrable, (e.slices t ht).square, ?_⟩
    intro φ _ _
    rw [e.gradients hH sol (h.dense hd) ht]
  kinetic := by
    intro d hd ν H hν hH a u p sol _
    exact ⟨(h.estimates hd hν hH sol).kinetic hH sol (h.dense hd)⟩

end MMSMPhysical.LocalNative.Deterministic
end
