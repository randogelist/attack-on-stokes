import ModifiedNSE.AllDimensions
import SingularClosure.Contracts
import MethbokeAddon.EhrenfestObstruction.Definitions

open MeasureTheory Set
open scoped ContDiff

namespace D1Transfer
open ModifiedNSE

theorem periodic_quotient_lift {E : Type*} (f : Periodic.Torus 3 → E) :
    SingularClosure.SpatialPeriodic (fun x => f (Periodic.quotientPoint x)) := by
  intro x i
  apply congrArg f
  funext j
  change ((x + SingularClosure.unitVector i) j : AddCircle (1 : ℝ)) =
    (x j : AddCircle (1 : ℝ))
  rw [PiLp.add_apply, AddCircle.coe_add]
  suffices ((SingularClosure.unitVector i) j : AddCircle (1 : ℝ)) = 0 by rw [this, add_zero]
  by_cases h : j = i
  · subst j
    simp [SingularClosure.unitVector]
  · simp [SingularClosure.unitVector, h]

#print axioms periodic_quotient_lift
/-- Integrating a quotient field agrees with integrating its lift on the
closed H0108 fundamental cube. -/
theorem torus_integral_eq_cube_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Periodic.Torus 3 → E) :
    (∫ x, f x) = ∫ x in SingularClosure.unitCube, f (Periodic.quotientPoint x) := by
  let G : (Fin 3 → ℝ) → E := fun x => f (fun i => x i)
  let box : Set (Fin 3 → ℝ) := Icc 0 1
  have hc : {x : Fin 3 → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1} =ᵐ[volume] box := by
    rw [volume_pi]
    simpa [box, Set.pi] using
      (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin 3 => (volume : Measure ℝ))
        (f := (0 : Fin 3 → ℝ)) (g := (1 : Fin 3 → ℝ)))
  have hbox : (fun x : SingularClosure.Vec => WithLp.ofLp x) ⁻¹' box =
      SingularClosure.unitCube := by
    ext x
    change ((0 : Fin 3 → ℝ) ≤ WithLp.ofLp x ∧ WithLp.ofLp x ≤ 1) ↔
      ∀ i, 0 ≤ x i ∧ x i ≤ 1
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩,
      fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  calc
    (∫ x, f x) = ∫ x in {x : Fin 3 → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1}, G x := by
      have h := UnitAddTorus.integral_preimage f (0 : Fin 3 → ℝ)
      change (∫ x, f x ∂Measure.pi (fun _ : Fin 3 =>
          (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))))) = _ at h
      simpa [G, volume_pi, AddCircle.volume_eq_smul_haarAddCircle] using h
    _ = ∫ x in box, G x := setIntegral_congr_set hc
    _ = ∫ x in SingularClosure.unitCube, f (Periodic.quotientPoint x) := by
      rw [← hbox]
      exact ((PiLp.volume_preserving_ofLp (Fin 3)).setIntegral_preimage_emb
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding G box).symm

#print axioms torus_integral_eq_cube_integral

private theorem isCompact_h0108_cube : IsCompact SingularClosure.unitCube := by
  let box : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ => Icc 0 1)
  have hc : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have he : (WithLp.toLp 2) '' box = SingularClosure.unitCube := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i (mem_univ i)
    · intro hx
      exact ⟨WithLp.ofLp x, fun i _ => hx i, rfl⟩
  rw [← he]
  exact hc.image (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))

theorem velocity_lift_mean_zero (f : Physical.Field 3)
    (hc : Continuous (fun x => f (Periodic.quotientPoint x)))
    (h : (∫ x, f x) = 0) :
    SingularClosure.MeanZero (fun x => f (Periodic.quotientPoint x)) :=
  ⟨hc.continuousOn.integrableOn_compact isCompact_h0108_cube,
    (torus_integral_eq_cube_integral f).symm.trans h⟩

theorem pressure_lift_mean_zero (f : Periodic.Torus 3 → ℝ)
    (hc : Continuous (fun x => f (Periodic.quotientPoint x)))
    (h : (∫ x, f x) = 0) :
    SingularClosure.PressureMeanZero (fun x => f (Periodic.quotientPoint x)) :=
  ⟨hc.continuousOn.integrableOn_compact isCompact_h0108_cube,
    (torus_integral_eq_cube_integral f).symm.trans h⟩

#print axioms velocity_lift_mean_zero
#print axioms pressure_lift_mean_zero

/-- A torus coordinate derivative is the ordinary directional derivative of
the corresponding periodic lift. -/
theorem coordinateDerivative_eq_lift_fderiv (f : Periodic.Torus 3 → ℝ)
    (x : Periodic.Space 3) (j : Fin 3)
    (hf : DifferentiableAt ℝ (fun y : Periodic.Space 3 =>
      f (Periodic.quotientPoint y)) x) :
    Periodic.coordinateDerivative f j (Periodic.quotientPoint x) =
      fderiv ℝ (fun y : Periodic.Space 3 => f (Periodic.quotientPoint y)) x
        (SingularClosure.unitVector j) := by
  let v := SingularClosure.unitVector j
  have hl : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hpath := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hquot (r : ℝ) : Periodic.quotientPoint (x + r • v) =
      Function.update (Periodic.quotientPoint x) j
        (Periodic.quotientPoint x j + (r : UnitAddCircle)) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [v, SingularClosure.unitVector, Periodic.quotientPoint,
        PiLp.add_apply, PiLp.smul_apply]
    · simp [v, SingularClosure.unitVector, Periodic.quotientPoint,
        PiLp.add_apply, PiLp.smul_apply, hi]
  unfold Periodic.coordinateDerivative
  simp_rw [← hquot]
  exact hpath.deriv

#print axioms coordinateDerivative_eq_lift_fderiv

/-- Iterating the coordinate derivative gives the second derivative of the
lift, with the same coordinate basis used by H0108. -/
theorem coordinateDerivative_twice_eq_lift_fderiv (f : Periodic.Torus 3 → ℝ)
    (x : Periodic.Space 3) (j k : Fin 3)
    (hf : ContDiff ℝ ∞ (fun y : Periodic.Space 3 =>
      f (Periodic.quotientPoint y))) :
    Periodic.coordinateDerivative (fun y => Periodic.coordinateDerivative f j y)
        k (Periodic.quotientPoint x) =
      fderiv ℝ (fun y : Periodic.Space 3 =>
        fderiv ℝ (fun z : Periodic.Space 3 => f (Periodic.quotientPoint z)) y
          (SingularClosure.unitVector j)) x (SingularClosure.unitVector k) := by
  have heq : (fun y : Periodic.Space 3 =>
      Periodic.coordinateDerivative f j (Periodic.quotientPoint y)) =
      (fun y : Periodic.Space 3 =>
        fderiv ℝ (fun z : Periodic.Space 3 => f (Periodic.quotientPoint z)) y
          (SingularClosure.unitVector j)) := by
    funext y
    exact coordinateDerivative_eq_lift_fderiv f y j (hf.differentiable (by simp) y)
  have hg : ContDiff ℝ 1 (fun y : Periodic.Space 3 =>
      Periodic.coordinateDerivative f j (Periodic.quotientPoint y)) := by
    rw [heq]
    exact (hf.fderiv_right (by decide)).clm_apply contDiff_const
  rw [coordinateDerivative_eq_lift_fderiv _ x k (hg.differentiable (by simp) x), heq]

#print axioms coordinateDerivative_twice_eq_lift_fderiv

/-- Taking a component commutes with the time derivative on the nonnegative
half-line, including the right derivative at zero. -/
theorem timeDerivative_lift_apply (u : Physical.Velocity 3) (t : ℝ)
    (x : Periodic.Space 3) (i : Fin 3) (ht : 0 ≤ t)
    (hu : DifferentiableWithinAt ℝ (fun r : ℝ => u r (Periodic.quotientPoint x))
      (Ici 0) t) :
    SingularClosure.timeDerivative (fun r y => u r (Periodic.quotientPoint y)) t x i =
      derivWithin (fun r : ℝ => u r (Periodic.quotientPoint x) i) (Ici 0) t := by
  let proj : Periodic.Space 3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
  have h := proj.hasFDerivAt.comp_hasDerivWithinAt t hu.hasDerivWithinAt
  exact (h.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm

#print axioms timeDerivative_lift_apply

private theorem lift_fderiv_apply (F : Periodic.Space 3 → Periodic.Space 3)
    (x v : Periodic.Space 3) (i : Fin 3) (hF : DifferentiableAt ℝ F x) :
    fderiv ℝ (fun y => F y i) x v = (fderiv ℝ F x v) i := by
  let proj : Periodic.Space 3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
  have h := (proj.hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  exact congrArg (fun L : Periodic.Space 3 →L[ℝ] ℝ => L v) h

theorem divergence_lift (f : Physical.Field 3) (x : Periodic.Space 3)
    (hf : DifferentiableAt ℝ (fun y => f (Periodic.quotientPoint y)) x) :
    SingularClosure.divergence (fun y => f (Periodic.quotientPoint y)) x =
      Periodic.divergence f (Periodic.quotientPoint x) := by
  unfold SingularClosure.divergence Periodic.divergence
  apply Finset.sum_congr rfl
  intro i _
  let proj : Periodic.Space 3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
  have hi : DifferentiableAt ℝ (fun y => f (Periodic.quotientPoint y) i) x :=
    proj.differentiableAt.comp x hf
  rw [coordinateDerivative_eq_lift_fderiv _ x i hi, lift_fderiv_apply _ _ _ _ hf]
  rfl

theorem gradient_lift_apply (p : Periodic.Torus 3 → ℝ)
    (x : Periodic.Space 3) (i : Fin 3)
    (hp : DifferentiableAt ℝ (fun y => p (Periodic.quotientPoint y)) x) :
    SingularClosure.gradient (fun y => p (Periodic.quotientPoint y)) x i =
      Periodic.coordinateDerivative p i (Periodic.quotientPoint x) :=
  (coordinateDerivative_eq_lift_fderiv p x i hp).symm

#print axioms divergence_lift
#print axioms gradient_lift_apply

theorem convection_lift_apply (f : Physical.Field 3) (x : Periodic.Space 3)
    (i : Fin 3)
    (hf : DifferentiableAt ℝ (fun y => f (Periodic.quotientPoint y)) x) :
    SingularClosure.convection (fun y => f (Periodic.quotientPoint y)) x i =
      ∑ j : Fin 3, f (Periodic.quotientPoint x) j *
        Periodic.coordinateDerivative (fun y => f y i) j (Periodic.quotientPoint x) := by
  let F : Periodic.Space 3 → Periodic.Space 3 := fun y => f (Periodic.quotientPoint y)
  let proj : Periodic.Space 3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
  have hi : DifferentiableAt ℝ (fun y => F y i) x := proj.differentiableAt.comp x hf
  have hb : ∑ j : Fin 3, F x j • SingularClosure.unitVector j = F x := by
    simpa [SingularClosure.unitVector, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (F x)
  change proj (fderiv ℝ F x (F x)) = _
  rw [← hb, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, map_smul]
  rw [coordinateDerivative_eq_lift_fderiv _ x j hi, lift_fderiv_apply _ _ _ _ hf]
  rfl

theorem laplacian_lift_apply (f : Physical.Field 3) (x : Periodic.Space 3)
    (i : Fin 3)
    (hf : ContDiff ℝ ∞ (fun y => f (Periodic.quotientPoint y))) :
    SingularClosure.laplacian (fun y => f (Periodic.quotientPoint y)) x i =
      ∑ j : Fin 3, Periodic.coordinateDerivative (fun y =>
        Periodic.coordinateDerivative (fun z => f z i) j y) j (Periodic.quotientPoint x) := by
  let F : Periodic.Space 3 → Periodic.Space 3 := fun y => f (Periodic.quotientPoint y)
  let proj : Periodic.Space 3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
  have hi : ContDiff ℝ ∞ (fun y => F y i) := proj.contDiff.comp hf
  change proj (∑ j : Fin 3, fderiv ℝ (fun y => fderiv ℝ F y
    (SingularClosure.unitVector j)) x (SingularClosure.unitVector j)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  let G := fun y => fderiv ℝ F y (SingularClosure.unitVector j)
  have hg : ContDiff ℝ 1 G := (hf.fderiv_right (by decide)).clm_apply contDiff_const
  have heq : (fun y => fderiv ℝ (fun z => F z i) y (SingularClosure.unitVector j)) =
      (fun y => G y i) := by
    funext y
    exact lift_fderiv_apply _ _ _ _ (hf.differentiable (by simp) y)
  rw [coordinateDerivative_twice_eq_lift_fderiv _ x j j hi, heq,
    lift_fderiv_apply _ _ _ _ (hg.differentiable (by simp) x)]
  rfl

#print axioms convection_lift_apply
#print axioms laplacian_lift_apply

/-- For smooth lifts, the 3D vector momentum equation is equivalent to the
quotient torus component equations at the same time and viscosity. -/
theorem periodic_equation_iff_lift (ν t : ℝ) (u : Physical.Velocity 3)
    (p : Periodic.Pressure 3) (ht : 0 ≤ t)
    (hu : ContDiff ℝ ∞ (fun x : Periodic.Space 3 => u t (Periodic.quotientPoint x)))
    (hp : ContDiff ℝ ∞ (fun x : Periodic.Space 3 => p t (Periodic.quotientPoint x)))
    (htime : ∀ x : Periodic.Space 3, DifferentiableWithinAt ℝ
      (fun r : ℝ => u r (Periodic.quotientPoint x)) (Ici 0) t) :
    Periodic.EquationAt ν u p t ↔
      ∀ x : Periodic.Space 3,
        SingularClosure.timeDerivative (fun r y => u r (Periodic.quotientPoint y)) t x +
          SingularClosure.convection (fun y => u t (Periodic.quotientPoint y)) x +
          SingularClosure.gradient (fun y => p t (Periodic.quotientPoint y)) x =
          ν • SingularClosure.laplacian (fun y => u t (Periodic.quotientPoint y)) x := by
  have surj : Function.Surjective (@Periodic.quotientPoint 3) := by
    intro x
    have h (j : Fin 3) : ∃ r : ℝ, (r : UnitAddCircle) = x j :=
      QuotientAddGroup.mk_surjective (x j)
    choose r hr using h
    exact ⟨WithLp.toLp 2 r, funext hr⟩
  have component (x : Periodic.Space 3) (i : Fin 3) :
      ((SingularClosure.timeDerivative (fun r y => u r (Periodic.quotientPoint y)) t x +
          SingularClosure.convection (fun y => u t (Periodic.quotientPoint y)) x +
          SingularClosure.gradient (fun y => p t (Periodic.quotientPoint y)) x) i =
        (ν • SingularClosure.laplacian (fun y => u t (Periodic.quotientPoint y)) x) i) ↔
        derivWithin (fun r : ℝ => u r (Periodic.quotientPoint x) i) (Ici 0) t +
          (∑ j, u t (Periodic.quotientPoint x) j *
            Periodic.coordinateDerivative (fun y => u t y i) j (Periodic.quotientPoint x)) +
          Periodic.coordinateDerivative (p t) i (Periodic.quotientPoint x) =
          ν * ∑ j, Periodic.coordinateDerivative (fun y =>
            Periodic.coordinateDerivative (fun z => u t z i) j y) j (Periodic.quotientPoint x) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      timeDerivative_lift_apply u t x i ht (htime x),
      convection_lift_apply _ x i (hu.differentiable (by simp) x),
      gradient_lift_apply _ x i (hp.differentiable (by simp) x),
      laplacian_lift_apply _ x i hu]
  constructor
  · intro h x
    ext i
    exact (component x i).mpr (h (Periodic.quotientPoint x) i)
  · intro h x i
    obtain ⟨y, rfl⟩ := surj x
    exact (component y i).mp (congrArg (fun z : Periodic.Space 3 => z i) (h y))

#print axioms periodic_equation_iff_lift

private theorem smooth_on_forward_of_windows {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ × Periodic.Space 3 → E)
    (hF : ∀ T : ℝ, 0 < T → ContDiffOn ℝ ∞ F (Ico 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ F SingularClosure.forwardSpacetime := by
  apply contDiffOn_of_locally_contDiffOn
  intro z hz
  have ht : 0 ≤ z.1 := hz
  let T := z.1 + 1
  have hT : 0 < T := by dsimp [T]; linarith
  refine ⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨by change z.1 < T; dsimp [T]; linarith, trivial⟩,
    (hF T hT).mono ?_⟩
  intro y hy
  exact ⟨⟨hy.1, hy.2.1⟩, trivial⟩

private theorem forward_spatial_slice {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × Periodic.Space 3 → E}
    (hF : ContDiffOn ℝ ∞ F SingularClosure.forwardSpacetime) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (fun x => F (t, x)) := by
  rw [← contDiffOn_univ]
  exact hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ht)

private theorem forward_time_slice {F : ℝ × Periodic.Space 3 → Periodic.Space 3}
    (hF : ContDiffOn ℝ ∞ F SingularClosure.forwardSpacetime)
    (x : Periodic.Space 3) {t : ℝ} (ht : 0 ≤ t) :
    DifferentiableWithinAt ℝ (fun r : ℝ => F (r, x)) (Ici 0) t := by
  have hs : ContDiffOn ℝ ∞ (fun r : ℝ => F (r, x)) (Ici 0) :=
    hF.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hr => hr)
  exact (hs.differentiableOn (by simp)) t ht

/-- A quotient-torus solution on every finite window lifts to a literal H0108
global periodic solution with the same initial field and viscosity. -/
theorem periodic_regular_lifts (ν : ℝ) (a : Physical.Field 3)
    (h : Periodic.Regular ν a) :
    ∃ (u : SingularClosure.Velocity) (p : SingularClosure.Pressure),
      SingularClosure.GlobalSmoothNSE ν (fun x => a (Periodic.quotientPoint x)) u p := by
  obtain ⟨u, p, windows⟩ := h
  have hu := smooth_on_forward_of_windows _ (fun T hT => (windows T hT).smooth_velocity)
  have hp := smooth_on_forward_of_windows _ (fun T hT => (windows T hT).smooth_pressure)
  have pick (t : ℝ) (ht : 0 ≤ t) :
      ∃ T : ℝ, t ∈ Ico 0 T ∧ Periodic.ClassicalOn ν a u p T :=
    ⟨t + 1, ⟨ht, by linarith⟩, windows (t + 1) (by linarith)⟩
  refine ⟨(fun t x => u t (Periodic.quotientPoint x)), (fun t x => p t (Periodic.quotientPoint x)),
    ⟨hu, hp, fun t _ => periodic_quotient_lift (u t), fun t _ => periodic_quotient_lift (p t),
      ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t ht x
    obtain ⟨T, hm, w⟩ := pick t ht
    rw [divergence_lift _ x ((forward_spatial_slice hu ht).differentiable (by simp) x)]
    exact w.solenoidal t hm _
  · intro t ht
    obtain ⟨T, hm, w⟩ := pick t ht
    exact (periodic_equation_iff_lift ν t u p ht
      (forward_spatial_slice hu ht) (forward_spatial_slice hp ht)
      (fun x => forward_time_slice hu x ht)).mp (w.equation t hm)
  · funext x
    exact congrArg (fun f : Physical.Field 3 => f (Periodic.quotientPoint x))
      (windows 1 zero_lt_one).initial
  · intro t ht
    obtain ⟨T, hm, w⟩ := pick t ht
    exact velocity_lift_mean_zero _ (forward_spatial_slice hu ht).continuous (w.mean_zero t hm)
  · intro t ht
    obtain ⟨T, hm, w⟩ := pick t ht
    exact pressure_lift_mean_zero _ (forward_spatial_slice hp ht).continuous
      (w.pressure_mean_zero t hm)

#print axioms periodic_regular_lifts

/-- Coordinate periodicity identifies any two lifts of the same torus point. -/
theorem periodic_eq_of_same_quotient {E : Type*} (f : SingularClosure.Vec → E)
    (hf : SingularClosure.SpatialPeriodic f) {x y : SingularClosure.Vec}
    (hxy : Periodic.quotientPoint x = Periodic.quotientPoint y) : f x = f y := by
  have hc (i : Fin 3) : ∃ n : ℤ, (n : ℝ) = x i - y i := by
    have h : (x i : AddCircle (1 : ℝ)) = (y i : AddCircle (1 : ℝ)) := congrFun hxy i
    have hz : ((x i - y i : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, h, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hz
    exact ⟨n, by simpa [← Int.cast_smul_eq_zsmul ℝ] using hn⟩
  choose n hn using hc
  have hsum : ∑ i : Fin 3, n i • SingularClosure.unitVector i = x - y := by
    simpa [← Int.cast_smul_eq_zsmul ℝ, hn, SingularClosure.unitVector,
      EuclideanSpace.basisFun_apply, PiLp.sub_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (x - y)
  have hperiod (s : Finset (Fin 3)) :
      Function.Periodic f (∑ i ∈ s, n i • SingularClosure.unitVector i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [Function.Periodic]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hp : Function.Periodic f (SingularClosure.unitVector i) := fun z => hf z i
      exact (Function.Periodic.zsmul hp (n i)).add_period ih
  have h := hperiod Finset.univ y
  rw [hsum] at h
  convert h using 2; abel

theorem periodic_descends {E : Type*} (f : SingularClosure.Vec → E)
    (hf : SingularClosure.SpatialPeriodic f) :
    ∃ g : Periodic.Torus 3 → E, ∀ x, g (Periodic.quotientPoint x) = f x := by
  have surj : Function.Surjective (@Periodic.quotientPoint 3) := by
    intro x
    have h (j : Fin 3) : ∃ r : ℝ, (r : UnitAddCircle) = x j :=
      QuotientAddGroup.mk_surjective (x j)
    choose r hr using h
    exact ⟨WithLp.toLp 2 r, funext hr⟩
  let rep := surj.hasRightInverse.choose
  have hrep := surj.hasRightInverse.choose_spec
  exact ⟨fun z => f (rep z), fun x => periodic_eq_of_same_quotient f hf (hrep _)⟩

#print axioms periodic_descends

/-- A literal global solution from a lifted datum supplies one quotient pair
on all positive windows, preserving the initial trace and pressure gauge. -/
theorem literal_periodic_regular_of_lift (ν : ℝ) (a : Physical.Field 3)
    {u : SingularClosure.Velocity} {p : SingularClosure.Pressure}
    (h : SingularClosure.GlobalSmoothNSE ν (fun x => a (Periodic.quotientPoint x)) u p) :
    Periodic.Regular ν a := by
  classical
  let U (t : ℝ) : Physical.Field 3 :=
    if ht : 0 ≤ t then (periodic_descends (u t) (h.velocity_periodic t ht)).choose
    else fun _ => 0
  let P (t : ℝ) : Periodic.Torus 3 → ℝ :=
    if ht : 0 ≤ t then (periodic_descends (p t) (h.pressure_periodic t ht)).choose
    else fun _ => 0
  have heU (t : ℝ) (ht : 0 ≤ t) (x : Periodic.Space 3) :
      U t (Periodic.quotientPoint x) = u t x := by
    simpa only [U, dif_pos ht] using
      (periodic_descends (u t) (h.velocity_periodic t ht)).choose_spec x
  have heP (t : ℝ) (ht : 0 ≤ t) (x : Periodic.Space 3) :
      P t (Periodic.quotientPoint x) = p t x := by
    simpa only [P, dif_pos ht] using
      (periodic_descends (p t) (h.pressure_periodic t ht)).choose_spec x
  have hu : ContDiffOn ℝ ∞ (fun z : ℝ × Periodic.Space 3 =>
      U z.1 (Periodic.quotientPoint z.2)) SingularClosure.forwardSpacetime :=
    h.velocity_smooth.congr (fun z hz => heU z.1 hz z.2)
  have hp : ContDiffOn ℝ ∞ (fun z : ℝ × Periodic.Space 3 =>
      P z.1 (Periodic.quotientPoint z.2)) SingularClosure.forwardSpacetime :=
    h.pressure_smooth.congr (fun z hz => heP z.1 hz z.2)
  have surj : Function.Surjective (@Periodic.quotientPoint 3) := by
    intro x
    have hc (j : Fin 3) : ∃ r : ℝ, (r : UnitAddCircle) = x j :=
      QuotientAddGroup.mk_surjective (x j)
    choose r hr using hc
    exact ⟨WithLp.toLp 2 r, funext hr⟩
  refine ⟨U, P, fun T _ => ⟨?_, hu.mono (fun _ hz => hz.1.1),
    hp.mono (fun _ hz => hz.1.1), ?_, ?_, ?_, ?_⟩⟩
  · funext y
    obtain ⟨x, rfl⟩ := surj y
    rw [heU 0 le_rfl, h.initial]
  · intro t ht
    apply (periodic_equation_iff_lift ν t U P ht.1
      (forward_spatial_slice hu ht.1) (forward_spatial_slice hp ht.1)
      (fun x => forward_time_slice hu x ht.1)).mpr
    intro x
    have htEq : SingularClosure.timeDerivative
        (fun r y => U r (Periodic.quotientPoint y)) t x =
        SingularClosure.timeDerivative u t x :=
      derivWithin_congr (fun r hr => heU r hr x) (heU t ht.1 x)
    rw [htEq, funext (heU t ht.1), funext (heP t ht.1)]
    exact h.equation t ht.1 x
  · intro t ht y
    obtain ⟨x, rfl⟩ := surj y
    rw [← divergence_lift _ x ((forward_spatial_slice hu ht.1).differentiable (by simp) x),
      funext (heU t ht.1)]
    exact h.divergence_free t ht.1 x
  · intro t ht
    rw [torus_integral_eq_cube_integral, funext (heU t ht.1)]
    exact (h.velocity_mean_zero t ht.1).2
  · intro t ht
    rw [torus_integral_eq_cube_integral, funext (heP t ht.1)]
    exact (h.pressure_mean_zero t ht.1).2

#print axioms literal_periodic_regular_of_lift

/-- The dimensional and literal universal periodic statements have identical
scope at dimension three and the same viscosity. -/
theorem dimensional_periodic_three_iff_literal (ν : ℝ) :
    AllDimensions.NSE_B 3 ν ↔ MethbokeAddon.EhrenfestObstruction.NSE_B ν := by
  constructor
  · intro h a ha
    obtain ⟨A, hA⟩ := periodic_descends a ha.periodic
    have hAe : (fun x => A (Periodic.quotientPoint x)) = a := funext hA
    have hs : ContDiff ℝ ∞ (fun x => A (Periodic.quotientPoint x)) :=
      hAe.symm ▸ ha.smooth
    have surj : Function.Surjective (@Periodic.quotientPoint 3) := by
      intro x
      have hc (j : Fin 3) : ∃ r : ℝ, (r : UnitAddCircle) = x j :=
        QuotientAddGroup.mk_surjective (x j)
      choose r hr using hc
      exact ⟨WithLp.toLp 2 r, funext hr⟩
    have hadm : Periodic.Admissible A := by
      refine ⟨hs, ?_, ?_⟩
      · intro x
        obtain ⟨y, rfl⟩ := surj x
        rw [← divergence_lift _ y (hs.differentiable (by simp) y), hAe]
        exact ha.divergence_free y
      · rw [torus_integral_eq_cube_integral, hAe]
        exact ha.mean_zero.2
    simpa only [hAe] using periodic_regular_lifts ν A (h ⟨A, hadm⟩)
  · intro h a
    have ha : SingularClosure.SmoothSigmaZero (fun x => a.val (Periodic.quotientPoint x)) := by
      refine ⟨a.property.1, periodic_quotient_lift a.val, ?_,
        velocity_lift_mean_zero a.val a.property.1.continuous a.property.2.2⟩
      intro x
      rw [divergence_lift _ x (a.property.1.differentiable (by simp) x)]
      exact a.property.2.1 _
    obtain ⟨u, p, hg⟩ := h _ ha
    exact literal_periodic_regular_of_lift ν a.val hg

#print axioms dimensional_periodic_three_iff_literal

end D1Transfer
