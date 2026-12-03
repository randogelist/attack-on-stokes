import PeriodicContract3D
import PlanarEnstrophy
import MethbokeAddon.WeakFouriermanB.LocalExistence
import MethbokeAddon.WeakFouriermanB.LocalClassicalUniqueness

namespace D1Transfer.PlanarRestart

open ModifiedNSE SingularClosure MethbokeAddon.WeakFouriermanB Set MeasureTheory
open scoped ContDiff

private theorem quotient_add (x z : Vec) : Periodic.quotientPoint (x + z) =
    Periodic.quotientPoint x + Periodic.quotientPoint z := by
  funext i
  change ((x i + z i : ℝ) : UnitAddCircle) = (x i : UnitAddCircle) + (z i : UnitAddCircle)
  rw [AddCircle.coe_add]

private theorem integral_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Vec → E) (hf : SpatialPeriodic f) (z : Vec) :
    (∫ x in unitCube, f (x + z)) = ∫ x in unitCube, f x := by
  obtain ⟨g,hg⟩ := periodic_descends f hf
  let G (y : Periodic.Torus 3) := g (y + Periodic.quotientPoint z)
  have he (x : Vec) : G (Periodic.quotientPoint x) = f (x+z) := by
    rw [← hg (x+z), quotient_add]
  simp_rw [← he, ← hg]
  rw [← torus_integral_eq_cube_integral G, ← torus_integral_eq_cube_integral g]
  exact integral_add_right_eq_self g _

private theorem translate_front {ν T : ℝ} {a : Field} {u : Velocity} {p : Pressure}
    (h : InitialClassicalFront ν T a u p) (z : Vec) :
    InitialClassicalFront ν T (fun x => a (x+z)) (fun t x => u t (x+z)) (fun t x => p t (x+z)) := by
  let S := initialFrontSpacetime T
  have sm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × Vec → E}
      (hF : ContDiffOn ℝ ∞ F S) : ContDiffOn ℝ ∞ (fun w : ℝ × Vec => F (w.1,w.2+z)) S :=
    hF.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contDiffOn (fun _ hw => hw)
  have per {E : Type} {f : Vec → E} (hf : SpatialPeriodic f) :
      SpatialPeriodic (fun x => f (x+z)) := by
    intro x j
    change f (x + unitVector j + z) = f (x+z)
    rw [add_right_comm, hf]
  have sl {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × Vec → E}
      (hF : ContDiffOn ℝ ∞ F S) {t : ℝ} (ht : t ∈ Ico 0 T) : Continuous (fun x => F (t,x+z)) :=
    continuousOn_univ.mp ((sm hF).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ht))
  refine ⟨sm h.velocity_smooth, sm h.pressure_smooth, fun t ht => per (h.velocity_periodic t ht),
    fun t ht => per (h.pressure_periodic t ht), ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    simpa only [divergence, coordinateDerivative, fderiv_comp_add_right] using h.divergence_free t ht (x+z)
  · intro t ht x
    have hd (i : Fin 3) : coordinateDerivative (fun y => u t (y+z)) i = fun y => coordinateDerivative (u t) i (y+z) := by
      funext y
      simp only [coordinateDerivative, fderiv_comp_add_right]
    simpa only [timeDerivative, convection, SingularClosure.gradient, laplacian,
      hd, fderiv_comp_add_right] using h.equation t ht (x+z)
  · rw [h.initial]
  · intro t ht
    exact ⟨(sl h.velocity_smooth ht).continuousOn.integrableOn_compact isCompact_unitCube,
      (integral_shift _ (h.velocity_periodic t ht) z).trans (h.velocity_mean_zero t ht).2⟩
  · intro t ht
    exact ⟨(sl h.pressure_smooth ht).continuousOn.integrableOn_compact isCompact_unitCube,
      (integral_shift _ (h.pressure_periodic t ht) z).trans (h.pressure_mean_zero t ht).2⟩

/-- All translational symmetries of a periodic datum persist on its actual
local classical front, including the normalized pressure. -/
theorem front_shift_invariant {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    {a : Field} {u : Velocity} {p : Pressure} (h : InitialClassicalFront ν T a u p)
    (z : Vec) (ha : ∀ x, a (x+z) = a x) {t : ℝ} (ht : t ∈ Ico 0 T) (x : Vec) :
    u t (x+z) = u t x ∧ p t (x+z) = p t x := by
  have tr := translate_front h z
  rw [funext ha] at tr
  obtain ⟨hv,hp⟩ := initial_classical_front_unique ν T T a _ u _ p hν hT hT tr h t (by simpa using ht)
  exact ⟨congrFun hv x, congrFun hp x⟩

#print axioms front_shift_invariant
/-- Drop the first coordinate, which is the direction of translation symmetry. -/
noncomputable def dropAxis : Vec →L[ℝ] Periodic.Space 2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 => PiLp.proj 2 (fun _ : Fin 3 => ℝ) i.succ)

noncomputable def insertZero : Periodic.Space 2 →L[ℝ] Vec :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Fin.cons 0 (fun i : Fin 2 => PiLp.proj 2 (fun _ : Fin 2 => ℝ) i)))

private def tail (y : Periodic.Torus 3) : Periodic.Torus 2 := fun i => y i.succ

noncomputable def extrude (a : Physical.Field 2) : Field :=
  fun x => insertZero (a (Periodic.quotientPoint (dropAxis x)))

private theorem integral_tail {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Periodic.Torus 2 → E) : (∫ y : Periodic.Torus 3, f (tail y)) = ∫ y, f y := by
  let e := MeasurableEquiv.piFinSuccAbove (n := 2) (fun _ => UnitAddCircle) 0
  have he := (volume_preserving_piFinSuccAbove (n := 2) (fun _ => UnitAddCircle) 0).integral_comp'
    (fun z : UnitAddCircle × Periodic.Torus 2 => f z.2)
  have heq (y : Periodic.Torus 3) : (e y).2 = tail y := by
    funext j
    change y ((0 : Fin 3).succAbove j) = y j.succ
    rw [Fin.succAbove_zero]
  change (∫ y, f (e y).2) = _ at he
  simp_rw [heq] at he
  rw [he]
  change (∫ z, f z.2 ∂(volume : Measure UnitAddCircle).prod (volume : Measure (Periodic.Torus 2))) = _
  rw [integral_fun_snd]
  simp [Measure.real, AddCircle.volume_eq_smul_haarAddCircle]

private theorem derivative_tail (f : Periodic.Torus 2 → ℝ) (i : Fin 2) (x : Periodic.Torus 3) :
    Periodic.coordinateDerivative (fun y => f (tail y)) i.succ x =
      Periodic.coordinateDerivative f i (tail x) := by
  unfold Periodic.coordinateDerivative
  congr 1
  funext r
  apply congrArg f
  funext j
  by_cases h : j = i
  · subst j
    simp [tail]
  · simp [tail, h]

private theorem divergence_extruded (a : Physical.Field 2) (x : Periodic.Torus 3) :
    Periodic.divergence (fun y => insertZero (a (tail y))) x = Periodic.divergence a (tail x) := by
  rw [Periodic.divergence, Fin.sum_univ_succ]
  have zero : Periodic.coordinateDerivative (fun y => insertZero (a (tail y)) 0) 0 x = 0 := by
    change deriv (fun _ : ℝ => (0 : ℝ)) 0 = 0
    simp
  rw [zero, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  change Periodic.coordinateDerivative (fun y => a (tail y) i) i.succ x = _
  exact derivative_tail (fun y => a y i) i x

theorem extrude_admissible {a : Physical.Field 2} (ha : Periodic.Admissible a) :
    SmoothSigmaZero (extrude a) := by
  let A (y : Periodic.Torus 3) := insertZero (a (tail y))
  have lift : (fun x => A (Periodic.quotientPoint x)) = extrude a := rfl
  have sm : ContDiff ℝ ∞ (extrude a) := insertZero.contDiff.comp (ha.1.comp dropAxis.contDiff)
  refine ⟨sm, periodic_quotient_lift A, ?_, ?_⟩
  · intro x
    rw [← lift, divergence_lift _ x (sm.differentiable (by simp) x), divergence_extruded]
    exact ha.2.1 _
  · apply velocity_lift_mean_zero A sm.continuous
    have H := integral_tail (fun y => insertZero (a y))
    have hi := periodic_integrable_of_continuous_lift ha.1.continuous
    exact H.trans ((insertZero.integral_comp_comm hi).trans (by rw [ha.2.2, map_zero]))

private theorem drop_shift (x : Vec) (z : ℝ) : dropAxis (x + z • unitVector 0) = dropAxis x := by
  ext i
  change (x + z • unitVector 0) i.succ = x i.succ
  simp [PiLp.add_apply, PiLp.smul_apply, unitVector]

/-- Every admissible native planar datum has a three-dimensional local
front at the Galerkin lifespan. Both velocity and normalized pressure
are independent of the additional coordinate on the full local interval. -/
theorem extruded_local_front {ν R : ℝ} (hν : 0 < ν) (hR : 0 ≤ R) {a : Physical.Field 2}
    (ha : Periodic.Admissible a) (bound : physicalDissipation (extrude a) ≤ R) :
    ∃ (u : Velocity) (p : Pressure), InitialClassicalFront ν (localGalerkinTime ν R) (extrude a) u p ∧
      ∀ t ∈ Ico (0:ℝ) (localGalerkinTime ν R), ∀ (x : Vec) (z : ℝ),
        u t (x + z • unitVector 0) = u t x ∧ p t (x + z • unitVector 0) = p t x := by
  obtain ⟨u,p,front⟩ := local_initial_classical_front_exists ν R hν hR _ (extrude_admissible ha) bound
  refine ⟨u,p,front,?_⟩
  intro t ht x z
  exact front_shift_invariant hν (localGalerkinTime_pos hν hR) front _ (by simp [extrude, drop_shift]) ht x

#print axioms extrude_admissible
#print axioms extruded_local_front
private theorem derivative_inactive (f : Periodic.Torus 2 → ℝ) (x : Periodic.Torus 3) :
    Periodic.coordinateDerivative (fun y => f (tail y)) 0 x = 0 := by
  have he (r : ℝ) : tail (Function.update x 0 (x 0 + (r : UnitAddCircle))) = tail x := by
    funext j
    simp [tail]
  unfold Periodic.coordinateDerivative
  simp_rw [he]
  simp

private theorem divergence_tail (w : Periodic.Torus 2 → Vec) (y : Periodic.Torus 3) :
    Periodic.divergence (fun z => w (tail z)) y = Periodic.divergence (fun z => dropAxis (w z)) (tail y) := by
  rw [Periodic.divergence, Fin.sum_univ_succ, derivative_inactive (fun z => w z 0), zero_add]
  apply Finset.sum_congr rfl
  intro i _
  exact derivative_tail (fun z => w z i.succ) i y

private theorem equation_tail {ν t : ℝ} (w : ℝ → Periodic.Torus 2 → Vec) (p : Periodic.Pressure 2)
    (h : Periodic.EquationAt ν (fun r y => w r (tail y)) (fun r y => p r (tail y)) t) :
    Periodic.EquationAt ν (fun r y => dropAxis (w r y)) p t := by
  intro y i
  let z : Periodic.Torus 3 := Fin.cons 0 y
  have hz : tail z = y := rfl
  have H := h z i.succ
  have d₂ (j : Fin 3) : (fun y => Periodic.coordinateDerivative
      (fun z => w t (tail z) i.succ) j y) =
      fun y => Fin.cases (fun _ : Periodic.Torus 2 => (0 : ℝ))
        (fun k => Periodic.coordinateDerivative (fun z => w t z i.succ) k) j (tail y) := by
    cases j using Fin.cases with
    | zero => exact funext (derivative_inactive (fun z => w t z i.succ))
    | succ k => exact funext (derivative_tail (fun z => w t z i.succ) k)
  simp only [Fin.sum_univ_succ, d₂, Fin.cases_zero, Fin.cases_succ,
    derivative_tail (p t), mul_zero, zero_add] at H
  have zero : Periodic.coordinateDerivative (fun _ : Periodic.Torus 3 => (0 : ℝ)) 0 z = 0 := by
    simp [Periodic.coordinateDerivative]
  simp only [zero, zero_add, derivative_tail, hz] at H
  exact H

private noncomputable def rep (y : Periodic.Torus 2) : Periodic.Space 2 :=
  WithLp.toLp 2 (fun i => (QuotientAddGroup.mk_surjective (y i)).choose)

private theorem rep_spec (y : Periodic.Torus 2) : Periodic.quotientPoint (rep y) = y := by
  funext i
  exact (QuotientAddGroup.mk_surjective (y i)).choose_spec

private theorem recover (x : Vec) : insertZero (dropAxis x) + x 0 • unitVector 0 = x := by
  ext i
  cases i using Fin.cases with
  | zero =>
    change (0 : ℝ) + x 0 * (unitVector 0) 0 = _
    simp [unitVector]
  | succ k =>
    change x k.succ + x 0 * (unitVector 0) k.succ = _
    simp [unitVector]

private theorem lift_slice {E : Type} (f : Vec → E) (hf : SpatialPeriodic f)
    (hs : ∀ (x : Vec) (z : ℝ), f (x + z • unitVector 0) = f x) (x : Vec) :
    f (insertZero (rep (tail (Periodic.quotientPoint x)))) = f x := by
  calc
    _ = f (insertZero (dropAxis x)) := by
      apply periodic_eq_of_same_quotient f hf
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ k => exact congrFun (rep_spec _) k
    _ = _ := (hs (insertZero (dropAxis x)) (x 0)).symm.trans (congrArg f (recover x))

/-- The Galerkin restart for the extruded datum supplies an actual native
two-dimensional classical window at the same viscosity and lifespan. -/
theorem planar_periodic_local_exists {ν R : ℝ} (hν : 0 < ν) (hR : 0 ≤ R) {a : Physical.Field 2}
    (ha : Periodic.Admissible a) (bound : physicalDissipation (extrude a) ≤ R) :
    ∃ (v : Physical.Velocity 2) (q : Periodic.Pressure 2),
      Periodic.ClassicalOn ν a v q (localGalerkinTime ν R) := by
  obtain ⟨u,p,front,symmetry⟩ := extruded_local_front hν hR ha bound
  let T := localGalerkinTime ν R
  let w (t : ℝ) (y : Periodic.Torus 2) := u t (insertZero (rep y))
  let q (t : ℝ) (y : Periodic.Torus 2) := p t (insertZero (rep y))
  let U (t : ℝ) (y : Periodic.Torus 3) := w t (tail y)
  let P (t : ℝ) (y : Periodic.Torus 3) := q t (tail y)
  have heU (t : ℝ) (ht : t ∈ Ico 0 T) (x : Vec) : U t (Periodic.quotientPoint x) = u t x :=
    lift_slice _ (front.velocity_periodic t ht) (fun x z => (symmetry t ht x z).1) x
  have heP (t : ℝ) (ht : t ∈ Ico 0 T) (x : Vec) : P t (Periodic.quotientPoint x) = p t x :=
    lift_slice _ (front.pressure_periodic t ht) (fun x z => (symmetry t ht x z).2) x
  let S := Ico (0:ℝ) T ×ˢ (univ : Set Vec)
  have su : ContDiffOn ℝ ∞ (fun z : ℝ × Vec => U z.1 (Periodic.quotientPoint z.2)) S :=
    (front.velocity_smooth.mono (show S ⊆ initialFrontSpacetime T from fun _ hz => hz.1)).congr (fun z hz => heU z.1 hz.1 z.2)
  have sp : ContDiffOn ℝ ∞ (fun z : ℝ × Vec => P z.1 (Periodic.quotientPoint z.2)) S :=
    (front.pressure_smooth.mono (show S ⊆ initialFrontSpacetime T from fun _ hz => hz.1)).congr (fun z hz => heP z.1 hz.1 z.2)
  have spatial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × Vec → E}
      (hf : ContDiffOn ℝ ∞ F S) {t : ℝ} (ht : t ∈ Ico 0 T) : ContDiff ℝ ∞ (fun x => F (t,x)) :=
    contDiffOn_univ.mp (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨ht,trivial⟩))
  have plane {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × Vec → E}
      (hf : ContDiffOn ℝ ∞ F S) : ContDiffOn ℝ ∞ (fun z : ℝ × Periodic.Space 2 => F (z.1,insertZero z.2))
        (Ico 0 T ×ˢ univ) :=
    hf.comp (contDiff_fst.prodMk (insertZero.contDiff.comp contDiff_snd)).contDiffOn (fun _ hz => ⟨hz.1,trivial⟩)
  refine ⟨fun t y => dropAxis (w t y), q, ?_, dropAxis.contDiff.comp_contDiffOn (plane su), plane sp, ?_, ?_, ?_, ?_⟩
  · funext y
    change dropAxis (u 0 (insertZero (rep y))) = a y
    rw [front.initial]
    change a (Periodic.quotientPoint (rep y)) = a y
    rw [rep_spec]
  · intro t ht
    apply equation_tail
    apply (periodic_equation_iff_lift ν t U P ht.1 (spatial su ht) (spatial sp ht) ?_).mpr
    · intro x
      have he : (fun r => U r (Periodic.quotientPoint x)) =ᶠ[nhdsWithin t (Ici 0)] fun r => u r x := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with r hr hT
        exact heU r ⟨hr,hT⟩ x
      have hd := he.derivWithin_eq_of_mem ht.1
      change derivWithin (fun r => U r (Periodic.quotientPoint x)) (Ici 0) t + _ + _ = _
      rw [hd, funext (heU t ht), funext (heP t ht)]
      exact front.equation t ht x
    · intro x
      have hs := su.comp (contDiff_id.prodMk (contDiff_const (c := x))).contDiffOn
        (show MapsTo (fun r : ℝ => (r,x)) (Ico 0 T) S from fun _ hr => ⟨hr,trivial⟩)
      exact ((hs.differentiableOn (by simp)) t ht).mono_of_mem_nhdsWithin
        (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)))
  · intro t ht y
    let x := insertZero (rep y)
    have h := front.divergence_free t ht x
    rw [← funext (heU t ht), divergence_lift _ x ((spatial su ht).differentiable (by simp) x)] at h
    change Periodic.divergence (fun y => w t (tail y)) (Periodic.quotientPoint x) = 0 at h
    rw [divergence_tail] at h
    change Periodic.divergence _ (Periodic.quotientPoint (rep y)) = 0 at h
    rwa [rep_spec] at h
  · intro t ht
    have H : (∫ y, w t y) = 0 := (integral_tail (w t)).symm.trans ((torus_integral_eq_cube_integral (U t)).trans
      (by rw [funext (heU t ht)]; exact (front.velocity_mean_zero t ht).2))
    have wc : Continuous (fun x : Periodic.Space 2 => w t (Periodic.quotientPoint x)) :=
      ((spatial su ht).comp insertZero.contDiff).continuous
    rw [dropAxis.integral_comp_comm (periodic_integrable_of_continuous_lift wc), H, map_zero]
  · intro t ht
    exact (integral_tail (q t)).symm.trans ((torus_integral_eq_cube_integral (P t)).trans
      (by rw [funext (heP t ht)]; exact (front.pressure_mean_zero t ht).2))

#print axioms planar_periodic_local_exists
private noncomputable abbrev μ : Measure ℝ := volume.restrict (Ioc 0 1)
private def point (z : ℝ × ℝ) : Periodic.Space 2 := WithLp.toLp 2 ![z.1,z.2]

private theorem integral_cube_drop (f : Periodic.Space 2 → ℝ) :
    (∫ x in unitCube, f (dropAxis x)) = ∫ z : ℝ × ℝ, f (point z) ∂μ.prod μ := by
  let G (x : Fin 3 → ℝ) := f (WithLp.toLp 2 (fun i : Fin 2 => x i.succ))
  let box : Set (Fin 3 → ℝ) := Icc 0 1
  have hb : (fun x : Vec => WithLp.ofLp x) ⁻¹' box = unitCube := by
    ext x
    exact ⟨fun h i => ⟨h.1 i,h.2 i⟩, fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩
  have hc : (univ.pi (fun _ : Fin 3 => Ioc (0:ℝ) 1)) =ᵐ[volume] box := by
    rw [volume_pi]
    exact Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin 3 => volume) (f := 0) (g := 1)
  have he := (measurePreserving_piFinSuccAbove (n := 2) (fun _ : Fin 3 => μ) 0).integral_comp'
    (fun z : ℝ × (Fin 2 → ℝ) => f (WithLp.toLp 2 z.2))
  have htail (x : Fin 3 → ℝ) : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0 x).2 =
      (fun i : Fin 2 => x i.succ) := by
    funext j
    change x ((0 : Fin 3).succAbove j) = x j.succ
    rw [Fin.succAbove_zero]
  have hμ : μ.real univ = 1 := by simp [μ, Measure.real]
  calc
    _ = ∫ x in box, G x := by
      rw [← hb]
      exact (PiLp.volume_preserving_ofLp (Fin 3)).setIntegral_preimage_emb
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding G box
    _ = ∫ x, G x ∂Measure.pi (fun _ => μ) := by
      rw [← setIntegral_congr_set hc, volume_pi, Measure.restrict_pi_pi]
    _ = ∫ z : ℝ × (Fin 2 → ℝ), f (WithLp.toLp 2 z.2) ∂μ.prod (Measure.pi (fun _ => μ)) := by
      simpa only [Function.comp_def, htail, G] using he
    _ = ∫ y : Fin 2 → ℝ, f (WithLp.toLp 2 y) ∂Measure.pi (fun _ => μ) := by
      rw [integral_fun_snd (fun y : Fin 2 → ℝ => f (WithLp.toLp 2 y)), hμ, one_smul]
    _ = _ := by
      have hh := (measurePreserving_finTwoArrow μ).integral_comp' (fun z => f (point z))
      have hp (y : Fin 2 → ℝ) : point (MeasurableEquiv.finTwoArrow y) = WithLp.toLp 2 y := by
        ext i
        fin_cases i <;> rfl
      simpa only [Function.comp_def, hp] using hh

private noncomputable def gradientDensity (a : Physical.Field 2) (x : Periodic.Space 2) : ℝ :=
  let d (i j : Fin 2) := fderiv ℝ (fun y : Periodic.Space 2 => a (Periodic.quotientPoint y) i) x (Euclidean.basis j)
  d 0 0 ^ 2 + d 0 1 ^ 2 + d 1 0 ^ 2 + d 1 1 ^ 2

private theorem gradient_extrude {a : Physical.Field 2}
    (ha : ContDiff ℝ ∞ (fun x : Periodic.Space 2 => a (Periodic.quotientPoint x))) (x : Vec) :
    gradientSquareDensity (extrude a) x = gradientDensity a (dropAxis x) := by
  let A (y : Periodic.Space 2) := a (Periodic.quotientPoint y)
  let y := dropAxis x
  have hA := (ha.differentiable (by simp) y).hasFDerivAt
  have hd := (insertZero.hasFDerivAt.comp x (hA.comp x dropAxis.hasFDerivAt)).fderiv
  change fderiv ℝ (extrude a) x = _ at hd
  let L (i : Fin 2) : Periodic.Space 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  have hc (i : Fin 2) := ((L i).hasFDerivAt.comp y hA).fderiv
  have h0 : dropAxis (unitVector 0) = 0 := by
    ext i
    change (unitVector 0) i.succ = 0
    simp [unitVector]
  have hj (i : Fin 2) : dropAxis (unitVector i.succ) = Euclidean.basis i := by
    ext k
    change (unitVector i.succ) k.succ = Euclidean.basis i k
    simp [unitVector, Euclidean.basis]
  have hx (i j : Fin 2) :
      fderiv ℝ (fun z : Periodic.Space 2 => A z i) y (Euclidean.basis j) =
        fderiv ℝ A y (Euclidean.basis j) i := congrArg (fun M : Periodic.Space 2 →L[ℝ] ℝ => M (Euclidean.basis j)) (hc i)
  unfold gradientSquareDensity coordinateDerivative gradientDensity
  change (∑ i : Fin 3, ∑ j : Fin 3, (fderiv ℝ (extrude a) x (unitVector i) j)^2) = _
  rw [hd]
  simp only [Fin.sum_univ_succ, ContinuousLinearMap.comp_apply, h0, hj, map_zero]
  let m (i j : Fin 2) := fderiv ℝ A y (Euclidean.basis j) i
  let d (i j : Fin 2) := fderiv ℝ (fun z => A z i) y (Euclidean.basis j)
  change _ = d 0 0 ^ 2 + d 0 1 ^ 2 + d 1 0 ^ 2 + d 1 1 ^ 2
  have hd' (i j : Fin 2) : d i j = m i j := hx i j
  simp only [hd']
  simp
  change (0^2 + (m 0 0 ^ 2 + m 1 0 ^ 2)) + (0^2 + (m 0 1 ^ 2 + m 1 1 ^ 2)) = _
  ring

private theorem dissipation_extrude {a : Physical.Field 2}
    (ha : ContDiff ℝ ∞ (fun x : Periodic.Space 2 => a (Periodic.quotientPoint x))) :
    physicalDissipation (extrude a) = ∫ z : ℝ × ℝ, gradientDensity a (point z) ∂μ.prod μ := by
  unfold physicalDissipation
  simp_rw [gradient_extrude ha]
  exact integral_cube_drop _

theorem extruded_dissipation_le_initial {ν T : ℝ} (hν : 0 < ν)
    {a : Physical.Field 2} {u : Physical.Velocity 2} {p : Periodic.Pressure 2}
    (front : Periodic.ClassicalOn ν a u p T) {s : ℝ} (hs : s ∈ Ico 0 T) :
    physicalDissipation (extrude (u s)) ≤ physicalDissipation (extrude a) := by
  have sm {r : ℝ} (hr : r ∈ Ico 0 T) : ContDiff ℝ ∞ (fun x => u r (Periodic.quotientPoint x)) :=
    contDiffOn_univ.mp (front.smooth_velocity.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨hr,trivial⟩))
  rw [← front.initial, dissipation_extrude (sm hs), dissipation_extrude (sm ⟨le_rfl,hs.1.trans_lt hs.2⟩)]
  exact planar_periodic_native_gradient_sq_le_initial front hν hs

#print axioms extruded_dissipation_le_initial
/-- Arbitrarily long planar windows assemble into the one velocity-pressure
pair required by the native global contract, via uniqueness on overlaps. -/
private theorem regular_of_windows {ν : ℝ} (hν : 0 < ν) {a : Physical.Field 2}
    (windows : ∀ T : ℝ, 0 < T → ∃ (v : Physical.Velocity 2) (q : Periodic.Pressure 2),
      Periodic.ClassicalOn ν a v q T) : Periodic.Regular ν a := by
  let W (s : ℝ) := max s 0 + 1
  have pos (s : ℝ) : 0 < W s := by dsimp [W]; positivity
  have ltW (s : ℝ) : s < W s := by dsimp [W]; linarith [le_max_left s 0]
  choose v q front using fun s : ℝ => windows (W s) (pos s)
  let U (s : ℝ) := v s s
  let P (s : ℝ) := q s s
  have agree {s H : ℝ} (hs : s ∈ Ico 0 (W H)) : U s = v H s ∧ P s = q H s := by
    let T := min (W s) (W H)
    have h := planar_periodic_classical_unique
      (periodic_classicalOn_restrict (front s) (min_le_left (W s) (W H)))
      (periodic_classicalOn_restrict (front H) (min_le_right (W s) (W H))) hν.le
    have hm : s ∈ Ico 0 T := ⟨hs.1, lt_min (ltW s) hs.2⟩
    exact ⟨h.1 hm, h.2 hm⟩
  refine ⟨U,P,?_⟩
  intro T hT
  have h := periodic_classicalOn_restrict (front T) (ltW T).le
  have inc {s : ℝ} (hs : s ∈ Ico 0 T) : s ∈ Ico 0 (W T) := ⟨hs.1, hs.2.trans (ltW T)⟩
  refine ⟨(front 0).initial, h.smooth_velocity.congr (fun z hz =>
    congrFun (agree (inc hz.1)).1 _), h.smooth_pressure.congr (fun z hz =>
    congrFun (agree (inc hz.1)).2 _), ?_, ?_, ?_, ?_⟩
  · intro s hs x i
    have eq : (fun r => U r x i) =ᶠ[nhdsWithin s (Ici 0)] fun r => v T r x i := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hs.2.trans (ltW T)))]
        with r hr hR
      rw [(agree (H := T) ⟨hr,hR⟩).1]
    have hd := eq.derivWithin_eq_of_mem hs.1
    change derivWithin (fun r => U r x i) (Ici 0) s + _ + _ = _
    rw [hd, (agree (inc hs)).1, (agree (inc hs)).2]
    exact h.equation s hs x i
  · intro s hs
    rw [(agree (inc hs)).1]
    exact h.solenoidal s hs
  · intro s hs
    rw [(agree (inc hs)).1]
    exact h.mean_zero s hs
  · intro s hs
    rw [(agree (inc hs)).2]
    exact h.pressure_mean_zero s hs

/-- Global regularity for every smooth solenoidal mean-zero periodic planar
datum at fixed positive viscosity, with the native normalized pressure. -/
theorem planar_periodic_regular {ν : ℝ} (hν : 0 < ν) {a : Physical.Field 2} (ha : Periodic.Admissible a) :
    Periodic.Regular ν a := by
  let R := max (physicalDissipation (extrude a)) 0
  have hr : 0 ≤ R := le_max_right _ _
  let δ := localGalerkinTime ν R
  have hδ : 0 < δ := localGalerkinTime_pos hν hr
  let W (n : ℕ) := ((n:ℝ) + 2) * (δ/2)
  have build (n : ℕ) : ∃ (u : Physical.Velocity 2) (p : Periodic.Pressure 2),
      Periodic.ClassicalOn ν a u p (W n) := by
    induction n with
    | zero =>
      have hw : W 0 = δ := by dsimp [W]; ring
      rw [hw]
      exact planar_periodic_local_exists hν hr ha (le_max_left _ _)
    | succ n ih =>
      obtain ⟨u,p,front⟩ := ih
      let S := ((n:ℝ)+1) * (δ/2)
      have hs : 0 < S := by dsimp [S]; positivity
      have hsw : S < W n := by dsimp [S,W]; nlinarith
      have hm : S ∈ Ico 0 (W n) := ⟨hs.le,hsw⟩
      have adm : Periodic.Admissible (u S) :=
        ⟨contDiffOn_univ.mp (front.smooth_velocity.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          (fun _ _ => ⟨hm,trivial⟩)), front.solenoidal S hm, front.mean_zero S hm⟩
      have bound := (extruded_dissipation_le_initial hν front hm).trans (le_max_left _ 0)
      obtain ⟨v,q,step⟩ := planar_periodic_local_exists hν hr adm bound
      have next := periodic_extend_of_local_restart_and_unique hs hsw hδ front step
        (fun _ _ _ _ _ _ e₁ e₂ => planar_periodic_classical_unique e₁ e₂ hν.le)
      have eq : W (n+1) = S + δ := by dsimp [W,S]; push_cast; ring
      rwa [eq]
  apply regular_of_windows hν
  intro T _
  obtain ⟨n,hn⟩ := exists_nat_gt (T/(δ/2))
  have hl := (div_lt_iff₀ (half_pos hδ)).mp hn
  obtain ⟨v,q,h⟩ := build n
  exact ⟨v,q,periodic_classicalOn_restrict h (by dsimp [W]; nlinarith)⟩

theorem planar_NSE_B (ν : ℝ) (hν : 0 < ν) : AllDimensions.NSE_B 2 ν :=
  fun a => planar_periodic_regular hν a.property

#print axioms planar_periodic_regular
#print axioms planar_NSE_B
end D1Transfer.PlanarRestart
