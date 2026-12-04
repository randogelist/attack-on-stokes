import Spine.Bridges.O4PeriodicPhysicalData
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # O4: physical smooth Stokes reference calibration on the half-line

The finite-band references in the original normalized graph coordinates
are realized by actual smooth periodic solenoidal fields, including the
initial endpoint. The literal Fourier coefficients come from the same
native Stokes velocity, not from an unrelated Galerkin solution.

The spectral core is used only for density of forced reference paths.
It is NOT asserted to be invariant under nonlinear NSE evolution.
This is source preparation; compilation and the nonlinear physical lift
are separate obligations.
-/

namespace AttackOnStokes.Bridges.O4PeriodicPhysicalReference

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open O4PeriodicHalfLine O4PeriodicPhysicalData
open scoped ENNReal Interval Topology ContDiff BigOperators

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable (q : ℕ)

abbrev E := FourierTrace.Velocity (q+2)
abbrev Freq := O4PeriodicPhysicalData.Freq q
abbrev Space := ModifiedNSE.Periodic.Space (q+2)
abbrev LatticeMode := Lattice (q+2)
abbrev point (k : LatticeMode q) : V q →L[ℝ] E q :=
  PeriodicGraph.point true k

private abbrev halfMeasure : Measure ℝ := volume.restrict (Ici (0 : ℝ))

/-- The factor √λ converts the lower-order physical force amplitude to
the trace order; √ν undoes the normalized graph force. -/
def modeSource (ν : ℝ) (g : ℝ → V q) (k : LatticeMode q) (t : ℝ) : E q :=
  (Real.sqrt ((model q).m k) * Real.exp ((ν*latticeEigen k)*t)) •
    point q k (Real.sqrt ν • g t)

/-- The integrating-factor solution, defined smoothly even for negative
times when the force representative extends smoothly there. -/
def modal (ν : ℝ) (a : V q) (g : ℝ → V q) (k : LatticeMode q) (t : ℝ) : E q :=
  Real.exp (-(ν*latticeEigen k)*t) •
    (point q k a + ∫ r in 0..t, modeSource q ν g k r)

private theorem primitive_smooth {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : ℝ → Y} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun t => ∫ r in 0..t, f r) := by
  have hd (t : ℝ) : HasDerivAt (fun t => ∫ r in 0..t, f r) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 t)
      hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      hf.continuous.continuousAt
  have hD : Differentiable ℝ (fun t => ∫ r in 0..t, f r) :=
    fun t => (hd t).differentiableAt
  have he : deriv (fun t => ∫ r in 0..t, f r) = f :=
    funext fun t => (hd t).deriv
  apply contDiff_infty.mpr
  intro n
  cases n with
  | zero => exact contDiff_zero.mpr hD.continuous
  | succ n =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨hD,by simp,?_⟩
    rw [he]
    exact contDiff_infty.mp hf n

theorem modal_smooth (ν : ℝ) (a : V q) (g : ℝ → V q)
    (hg : ContDiff ℝ ∞ g) (k : LatticeMode q) :
    ContDiff ℝ ∞ (modal q ν a g k) := by
  have hs : ContDiff ℝ ∞ (modeSource q ν g k) := by
    unfold modeSource
    exact (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ =>
      Real.sqrt ((model q).m k)*Real.exp ((ν*latticeEigen k)*t))).smul
      ((point q k).contDiff.comp (hg.const_smul _))
  unfold modal
  exact (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ =>
    Real.exp (-(ν*latticeEigen k)*t))).smul
      (contDiff_const.add (primitive_smooth hs))

/-- The modal extension agrees with the actual half-line Stokes
evaluation for every nonnegative time, including zero and the ends
of all the cofinal windows. -/
theorem modal_eq_velocity {ν : ℝ} (hν : 0 < ν)
    (x : Coordinate q) (g : ℝ → V q)
    (hg : (x.snd : ℝ → V q) =ᵐ[halfMeasure] g)
    (k : LatticeMode q) {t : ℝ} (ht : 0 ≤ t) :
    point q k (O4PeriodicAtlas.velocity q hν x t) =
      modal q ν x.fst g k t := by
  let T := horizon ⌊t⌋₊
  let hT : 0 < T := horizon_pos ⌊t⌋₊
  let M := model q
  let z := restriction q T x
  let u := GraphData.solve M false hT hν z
  have htT : t ∈ Icc 0 T := ⟨ht,(Nat.lt_floor_add_one t).le⟩
  have ec := GraphData.data_eq M false hT hν z
  have ha : u.1.1 = x.fst :=
    (congrArg Prod.fst (graphEquiv_apply M false hT hν u)).symm.trans
      (congrArg Prod.fst ec)
  let f := (StokesGraph.coordinates (StokesSpectrum.J M) (StokesSpectrum.D M false) ν u).2
  have ef : f = Real.sqrt ν • z.snd :=
    congrArg Prod.snd ((graphEquiv_apply M false hT hν u).symm.trans ec)
  have hs : volume.restrict (Icc 0 T) ≤ halfMeasure :=
    Measure.restrict_mono_set _ (fun _ h => h.1)
  have hf : (f : ℝ → V q) =ᵐ[volume.restrict (Icc 0 T)]
      fun r => Real.sqrt ν • g r := by
    rw [ef]
    filter_upwards [Lp.coeFn_smul (Real.sqrt ν) z.snd,
      restriction_ae q T x,hg.filter_mono (ae_mono hs)] with r h1 h2 h3
    exact h1.trans (congrArg (fun w : V q => Real.sqrt ν • w) (h2.trans h3))
  have hm := PeriodicGraph.mode_formula (d:=q+2) true (ν:=ν) hT u k t htT
  change point q k (O4PeriodicAtlas.velocity q hν x t) =
    Real.exp (-(ν*latticeEigen k)*t) • point q k u.1.1 +
      ∫ r in 0..t, (Real.sqrt (M.m k)*Real.exp (-(ν*latticeEigen k)*(t-r))) •
        point q k (f r) at hm
  rw [hm,ha,modal,smul_add,← intervalIntegral.integral_smul]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_imp_of_ae_restrict hf] with r hr hmem
  rw [uIoc_of_le ht] at hmem
  rw [hr ⟨hmem.1.le,hmem.2.trans htT.2⟩]
  change (Real.sqrt (M.m k)*Real.exp (-(ν*latticeEigen k)*(t-r))) •
    point q k (Real.sqrt ν • g r) =
    Real.exp (-(ν*latticeEigen k)*t) •
      ((Real.sqrt (M.m k)*Real.exp ((ν*latticeEigen k)*r)) •
        point q k (Real.sqrt ν • g r))
  rw [smul_smul]
  have hex : Real.exp (-(ν*latticeEigen k)*t)*Real.exp ((ν*latticeEigen k)*r) =
      Real.exp (-(ν*latticeEigen k)*(t-r)) := by
    rw [← Real.exp_add]
    congr 1 <;> ring
  rw [← hex]
  congr 1 <;> ring

/-- A linear Stokes path cannot create frequencies outside the union
of the initial and forcing bands. -/
theorem modal_zero (ν : ℝ) (a : V q) (g : ℝ → V q)
    {n m : ℕ} (ha : O4PeriodicReference.band q n a = a)
    (hg : ∀ t, O4PeriodicReference.band q m (g t) = g t)
    (k : LatticeMode q) (hk : ¬ (model q).m k ≤ max n m) (t : ℝ) :
    modal q ν a g k t = 0 := by
  have hn : ¬ (model q).m k ≤ n := fun h =>
    hk (h.trans (by exact_mod_cast le_max_left n m))
  have hm : ¬ (model q).m k ≤ m := fun h =>
    hk (h.trans (by exact_mod_cast le_max_right n m))
  have h0 : point q k a = 0 := by
    change a.val k = 0
    exact (congrArg (fun b : V q => b.val k) ha.symm).trans
      (O4PeriodicReference.band_zero q n a k hn)
  have h1 (r : ℝ) : point q k (g r) = 0 := by
    change (g r).val k = 0
    exact (congrArg (fun b : V q => b.val k) (hg r).symm).trans
      (O4PeriodicReference.band_zero q m (g r) k hm)
  have hz : modeSource q ν g k = fun _ => 0 := by
    funext r
    simp [modeSource,map_smul,h1 r]
  simp [modal,h0,hz]

theorem velocity_band {ν : ℝ} (hν : 0 < ν) (x : Coordinate q)
    (g : ℝ → V q) (he : (x.snd : ℝ → V q) =ᵐ[halfMeasure] g)
    {n m : ℕ} (ha : O4PeriodicReference.band q n x.fst = x.fst)
    (hg : ∀ t, O4PeriodicReference.band q m (g t) = g t)
    {t : ℝ} (ht : 0 ≤ t) :
    O4PeriodicReference.band q (max n m) (O4PeriodicAtlas.velocity q hν x t) =
      O4PeriodicAtlas.velocity q hν x t := by
  let b := O4PeriodicAtlas.velocity q hν x t
  apply Subtype.ext
  apply Lp.ext
  apply Measure.ae_count_iff.mpr
  intro k
  by_cases hk : (model q).m k ≤ max n m
  · have h := Measure.ae_count_iff.mp
      (multiplier_ae (model q) (FourierTrace.cut (model q) (max n m)) b) k
    simpa [O4PeriodicReference.band,StokesSpectrum.P,FourierTrace.cut,hk] using h
  · have e := (modal_eq_velocity q hν x g he k ht).trans
      (modal_zero q ν x.fst g ha hg k hk t)
    change b.val k = 0 at e
    exact (O4PeriodicReference.band_zero q (max n m) b k hk).trans e.symm

/-- Physical Fourier amplitudes of the smooth modal extension, with
exactly the same critical weight and zero mode as the native data. -/
def coefficientCurve (ν : ℝ) (a : V q) (g : ℝ → V q)
    (t : ℝ) (k : Freq q) (i : Fin (q+2)) : ℂ :=
  if hk : k ≠ 0 then
    (((model q).m ⟨k,hk⟩^(-(order q)/2)) • modal q ν a g ⟨k,hk⟩ t) i
  else 0

theorem coefficientCurve_smooth (ν : ℝ) (a : V q) (g : ℝ → V q)
    (hg : ContDiff ℝ ∞ g) (k : Freq q) (i : Fin (q+2)) :
    ContDiff ℝ ∞ (fun t => coefficientCurve q ν a g t k i) := by
  by_cases hk : k = 0
  · simp [coefficientCurve,hk]
  · simp only [coefficientCurve,dif_pos hk]
    exact (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin (q+2) => ℂ) i).contDiff.comp
      ((modal_smooth q ν a g hg ⟨k,hk⟩).const_smul _)

theorem coefficientCurve_eq {ν : ℝ} (hν : 0 < ν)
    (x : Coordinate q) (g : ℝ → V q)
    (hg : (x.snd : ℝ → V q) =ᵐ[halfMeasure] g) {t : ℝ} (ht : 0 ≤ t)
    (k : Freq q) (i : Fin (q+2)) :
    coefficientCurve q ν x.fst g t k i =
      raw q (order q) (O4PeriodicAtlas.velocity q hν x t) k i := by
  by_cases hk : k = 0
  · simp [coefficientCurve,raw,hk]
  · rw [coefficientCurve,dif_pos hk,raw_nonzero q _ _ k hk i]
    rw [← modal_eq_velocity q hν x g hg ⟨k,hk⟩ ht] <;> rfl

/-- The actual native periodic field attached to a half-line coordinate.
It is smooth for the reference core by the finite-mode argument below. -/
def physicalVelocity {ν : ℝ} (hν : 0 < ν) (x : Coordinate q) (t : ℝ) :
    ModifiedNSE.Physical.Field (q+2) :=
  ModifiedNSE.PhysicalFourierSynthesis.field
    (raw q (order q) (O4PeriodicAtlas.velocity q hν x t))

def PhysicalReference {ν : ℝ} (hν : 0 < ν) (x : Coordinate q) : Prop :=
  (∀ t, 0 ≤ t →
    ModifiedNSE.Periodic.Admissible (physicalVelocity q hν x t) ∧
      ModifiedNSE.Physical.coeff (physicalVelocity q hν x t) =
        raw q (order q) (O4PeriodicAtlas.velocity q hν x t)) ∧
  ContDiffOn ℝ ∞ (fun z : ℝ × Space q =>
    physicalVelocity q hν x z.1 (ModifiedNSE.Periodic.quotientPoint z.2))
    (Ici 0 ×ˢ univ)

/-- Every concrete dense spectral reference has a single jointly smooth
physical realization on the closed half-line and exact original
coefficients. In particular its initial trace is not altered. -/
theorem core_physical {ν : ℝ} (hν : 0 < ν) (x : Coordinate q)
    (hx : x ∈ O4PeriodicReference.referenceCore q) :
    PhysicalReference q hν x := by
  obtain ⟨⟨n,ha⟩,m,g,he,hs,hg,_⟩ := hx
  have hf (t : ℝ) (ht : 0 ≤ t) :
      smoothData q (O4PeriodicAtlas.velocity q hν x t) :=
    dataCore_smooth q ⟨max n m,velocity_band q hν x g he ha hg ht⟩
  refine ⟨fun t ht => ⟨D2_TORUS.reconstructed_admissible (hf t ht),
    D2_TORUS.reconstructed_coeff (hf t ht)⟩,?_⟩
  let B : Set (Freq q) := (fun k : LatticeMode q => k.val) ''
    {k : LatticeMode q | (model q).m k ≤ max n m}
  have hB : B.Finite :=
    (O4PeriodicReference.finite_band q (max n m)).image _
  let S := hB.toFinset
  have zero_out (t : ℝ) (k : Freq q) (i : Fin (q+2)) (hk : k ∉ S) :
      coefficientCurve q ν x.fst g t k i = 0 := by
    by_cases hz : k = 0
    · simp [coefficientCurve,hz]
    · have hnot : ¬ (model q).m (⟨k,hz⟩ : LatticeMode q) ≤ max n m := by
        intro h
        apply hk
        exact (Set.Finite.mem_toFinset hB).2 ⟨⟨k,hz⟩,h,rfl⟩
      simp only [coefficientCurve,dif_pos hz,
        modal_zero q ν x.fst g ha hg ⟨k,hz⟩ hnot t,smul_zero] <;> rfl
  let U (z : ℝ × Space q) : ModifiedNSE.Periodic.Space (q+2) :=
    WithLp.toLp 2 (fun i => (∑ k ∈ S,
      ModifiedNSE.PhysicalFourierSynthesis.fourierCharacter k z.2 *
      coefficientCurve q ν x.fst g z.1 k i).re)
  have hU : ContDiff ℝ ∞ U := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (q+2) => ℝ)).symm.toContinuousLinearMap.contDiff.comp
    apply contDiff_pi.mpr
    intro i
    apply Complex.reCLM.contDiff.comp
    apply ContDiff.sum
    intro k _
    exact ((ModifiedNSE.PhysicalFourierSynthesis.fourierCharacter_contDiff k).comp contDiff_snd).mul
      ((coefficientCurve_smooth q ν x.fst g hs k i).comp contDiff_fst)
  apply hU.contDiffOn.congr
  intro z hz
  ext i
  change (∑' k : Freq q,
    UnitAddTorus.mFourier k (ModifiedNSE.Periodic.quotientPoint z.2) *
      raw q (order q) (O4PeriodicAtlas.velocity q hν x z.1) k i).re =
    (∑ k ∈ S, ModifiedNSE.PhysicalFourierSynthesis.fourierCharacter k z.2 *
      coefficientCurve q ν x.fst g z.1 k i).re
  simp_rw [← coefficientCurve_eq q hν x g he hz.1,
    ← ModifiedNSE.PhysicalFourierSynthesis.character_eq_torus]
  rw [tsum_eq_sum (s:=S) (fun k hk => by rw [zero_out z.1 k i hk,mul_zero])]

theorem physical_reference_initial {ν : ℝ} (hν : 0 < ν) (x : Coordinate q)
    (hx : x ∈ O4PeriodicReference.referenceCore q) :
    physicalVelocity q hν x 0 =
      (decode q x.fst (dataCore_smooth q hx.1)).val := by
  unfold physicalVelocity decode
  rw [O4PeriodicAtlas.velocity_initial] <;> rfl

/-- Physical smooth reference density in the original half-line graph.
The formerly abstract smooth-reference premise is discharged by actual
physical Fourier synthesis, not merely by coefficient support. -/
theorem GGH_PERIODIC_PHYSICAL_REFERENCE_DENSITY {ν : ℝ} (hν : 0 < ν) :
    GGHSmoothReferenceDense (O4PeriodicGraph.trace q)
      (smoothData q) (PhysicalReference q hν) := by
  intro u ε hε
  obtain ⟨v,hv,ha,hd⟩ :=
    O4PeriodicReference.GGH_PERIODIC_HALF_LINE_REFERENCE_DENSITY q u ε hε
  exact ⟨v,core_physical q hν v hv,dataCore_smooth q ha,hd⟩

theorem GGH_PERIODIC_STRICT_PHYSICAL_REFERENCE_ADMISSION {ν : ℝ} (hν : 0 < ν)
    (a : V q) :
    a ∈ O4PeriodicAtlas.admitted q hν ↔
      ∃ w : GGHRegularRepresentative (O4PeriodicGraph.product q hν)
        (O4PeriodicGraph.heat q) (O4PeriodicGraph.trace q)
        (smoothData q) (PhysicalReference q hν), w.readout = a :=
  O4PeriodicAtlas.strict_iff_admitted q hν _ _
    (GGH_PERIODIC_PHYSICAL_REFERENCE_DENSITY q hν) a

#check @modal_eq_velocity
#check @core_physical
#check @physical_reference_initial
#check @GGH_PERIODIC_PHYSICAL_REFERENCE_DENSITY
#check @GGH_PERIODIC_STRICT_PHYSICAL_REFERENCE_ADMISSION

end
end AttackOnStokes.Bridges.O4PeriodicPhysicalReference
