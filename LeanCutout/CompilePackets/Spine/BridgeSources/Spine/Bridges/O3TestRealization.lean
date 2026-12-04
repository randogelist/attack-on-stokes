import Spine.Bridges.O3TestGeometry
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! O3.3: realize compact test jets in the physical energy space.

The trace, derivative bounds and work measurability follow from the
actual compact-test geometry, not from assumptions about the nonlinear
weak path. This feeds the existing momentum-boundary and shifted-witness
construction on both physical domains. Candidate source, uncompiled.
-/
namespace AttackOnStokes.Bridges.O3TestRealization
open MeasureTheory Set Filter Function
open scoped ENNReal Topology InnerProductSpace BigOperators
open D3_QFB.EnergyPath O3TestGeometry O3MomentumLocalization
open O3CompactPairingBounds

noncomputable section
set_option autoImplicit false

section Slice
variable {d : ℕ} {Omega : Type*} [TopologicalSpace Omega] [T2Space Omega]
    [MeasurableSpace Omega] [OpensMeasurableSpace Omega]
    (mu : Measure Omega) [IsFiniteMeasureOnCompacts mu]
variable (f : ℝ × Omega → Vec d) (cf : Continuous f)
    (hf : HasCompactSupport f)

private theorem projected_support (t : ℝ) :
    support (fun x => f (t,x)) ⊆ Prod.snd '' tsupport f := by
  intro x hx
  exact ⟨(t,x),subset_tsupport f hx,rfl⟩

private theorem projected_compact : IsCompact (Prod.snd '' tsupport f) :=
  (show IsCompact (tsupport f) from hf).image continuous_snd

theorem slice_mem (t : ℝ) : MemLp (fun x => f (t,x)) 2 mu :=
  (cf.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      (projected_compact f hf) (projected_support f t))

def slice (t : ℝ) : Lp (Vec d) 2 mu :=
  (slice_mem mu f cf hf t).toLp _

theorem slice_ae (t : ℝ) :
    (fun x => slice mu f cf hf t x) =ᵐ[mu] fun x => f (t,x) :=
  MemLp.coeFn_toLp _

theorem slice_sq (t : ℝ) :
    ‖slice mu f cf hf t‖^2 = ∫ x, ‖f (t,x)‖^2 ∂mu := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [slice_ae mu f cf hf t] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

theorem slice_diff_sq (r t : ℝ) :
    ‖slice mu f cf hf r-slice mu f cf hf t‖^2 =
      ∫ x, ‖f (r,x)-f (t,x)‖^2 ∂mu := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (slice mu f cf hf r) (slice mu f cf hf t),
    slice_ae mu f cf hf r,slice_ae mu f cf hf t] with x hd hr ht
  rw [hd,hr,ht,real_inner_self_eq_norm_sq]

/-- Joint continuity with a common compact spatial support gives
strong L² continuity of the exact time-slice map. -/
theorem slice_continuous : Continuous (slice mu f cf hf) := by
  rw [continuous_iff_continuousAt]
  intro t
  let G (r : ℝ) := ∫ x, ‖f (r,x)-f (t,x)‖^2 ∂mu
  have hc : Continuous (fun z : ℝ × Omega => ‖f z-f (t,z.2)‖^2) :=
    (cf.sub (cf.comp (continuous_const.prodMk continuous_snd))).norm.pow 2
  have hG : Continuous G := by
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support
      (k:=Prod.snd '' tsupport f) (projected_compact f hf)
    · exact hc.continuousOn
    · intro r x _ hx
      have hz (s : ℝ) : f (s,x) = 0 := by
        by_contra hn
        exact hx ⟨(s,x),subset_tsupport f hn,rfl⟩
      simp only [hz r,hz t,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  have h0 : G t = 0 := by simp [G]
  rw [Metric.continuousAt_iff]
  intro eps heps
  obtain ⟨delta,hdelta,hnear⟩ :=
    Metric.continuousAt_iff.mp (hG.continuousAt (x:=t)) (eps^2) (by positivity)
  refine ⟨delta,hdelta,?_⟩
  intro r hr
  have h := hnear hr
  rw [Real.dist_eq,h0,sub_zero] at h
  have hsq := slice_diff_sq mu f cf hf r t
  change ‖slice mu f cf hf r-slice mu f cf hf t‖^2 = G r at hsq
  rw [dist_eq_norm]
  nlinarith only [abs_lt.mp h,hsq,heps,
    norm_nonneg (slice mu f cf hf r-slice mu f cf hf t)]

/-- One finite nonnegative constant bounds both the pointwise field and
its integrated squared norm on a compact physical time slab. -/
theorem slice_uniform {T : ℝ} :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ z, ‖f z‖ ≤ K) ∧
      ∀ t ∈ Icc 0 T, (∫ x, ‖f (t,x)‖^2 ∂mu) ≤ K := by
  obtain ⟨C,hC⟩ := hf.exists_bound_of_continuous cf
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) T)).exists_bound_of_continuousOn
    (((slice_continuous mu f cf hf).norm.pow 2).continuousOn)
  let K := max 0 (max C B)
  refine ⟨K,le_max_left _ _,fun z => (hC z).trans
    ((le_max_left C B).trans (le_max_right 0 _)),?_⟩
  intro t ht
  rw [← slice_sq mu f cf hf t]
  have hb := hB t ht
  rw [Real.norm_of_nonneg (sq_nonneg _)] at hb
  exact hb.trans ((le_max_right C B).trans (le_max_right 0 _))
end Slice

private theorem measurable_sum {A I : Type*} [MeasurableSpace A]
    {mu : Measure A} (f : I → A → ℝ)
    (hf : ∀ i, AEStronglyMeasurable (f i) mu) (s : Finset I) :
    AEStronglyMeasurable (fun x => ∑ i ∈ s, f i x) mu := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : A => (0:ℝ)) mu)
  | insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using (hf i).add ih

section Physical
variable {d : ℕ} {Omega : Type*} [TopologicalSpace Omega] [T2Space Omega]
    [SecondCountableTopology Omega] [MeasurableSpace Omega] [BorelSpace Omega]
    (M : Space d Omega) [SFinite M.μ] [IsFiniteMeasureOnCompacts M.μ]
variable {nu : ℝ} {a : Field M} {U : ℝ → Field M}

/-- The scalar work is measurable by the physical witness's own product
measurability and the joint continuous compact test jets. -/
theorem work_measurable (h : Witness M nu a U)
    (phi : Velocity (d:=d) (Ω:=Omega)) (J : CompactJets M phi) :
    AEStronglyMeasurable (work M nu h.raw h.grad phi)
      (volume.restrict (Ici 0)) := by
  let mu := (volume.restrict (Ici (0:ℝ))).prod M.μ
  have hu : AEStronglyMeasurable (fun z : ℝ × Omega => h.raw z.1 z.2) mu :=
    h.measurableRaw
  have hd : AEStronglyMeasurable (timeJet phi) mu :=
    J.timeCont.aestronglyMeasurable
  have hs (i : Fin d) : AEStronglyMeasurable (spaceJet M phi i) mu :=
    (J.spaceCont i).aestronglyMeasurable
  have hA := hu.inner hd
  have hB (i : Fin d) :
      AEStronglyMeasurable
        (fun z : ℝ × Omega => h.raw z.1 z.2 i *
          ⟪h.raw z.1 z.2,spaceJet M phi i z⟫_ℝ) mu :=
    ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hu).mul
      (hu.inner (hs i))
  have hC (i : Fin d) :
      AEStronglyMeasurable
        (fun z : ℝ × Omega => ⟪h.grad z.1 i z.2,spaceJet M phi i z⟫_ℝ) mu :=
    (h.measurableGrad i).inner (hs i)
  have hsumB := measurable_sum _ hB Finset.univ
  have hsumC := measurable_sum _ hC Finset.univ
  have hm : AEStronglyMeasurable
      (fun z : ℝ × Omega => momentumDensity M nu h.raw h.grad phi z.1 z.2) mu :=
    (hA.add hsumB).sub (hsumC.const_mul nu)
  exact hm.integral_prod_right'

/-- The native compact test input package is derived from the domain
geometry. No continuity of the energy solution in higher norms, no
Serrin estimate, and no new weak-equation assumption is used. -/
theorem inputs_of_jets (h : Witness M nu a U)
    (geometry : ∀ phi : Velocity (d:=d) (Ω:=Omega), weakTest M phi →
      CompactJets M phi) : CompactTestInputs M h := by
  constructor
  · intro phi hphi
    let J := geometry phi hphi
    exact ⟨slice M.μ (Function.uncurry phi) J.testCont J.testCompact,
      (slice_continuous M.μ _ J.testCont J.testCompact).continuousOn,
      fun t _ => slice_ae M.μ _ J.testCont J.testCompact t⟩
  · intro phi hphi T _
    let J := geometry phi hphi
    let jets : Option (Fin d) → (ℝ × Omega → Vec d)
      | none => timeJet phi
      | some i => spaceJet M phi i
    have hc (i : Option (Fin d)) : Continuous (jets i) := by
      cases i with
      | none => exact J.timeCont
      | some i => exact J.spaceCont i
    have hcomp (i : Option (Fin d)) : HasCompactSupport (jets i) := by
      cases i with
      | none => exact J.timeCompact
      | some i => exact J.spaceCompact i
    have hbounds (i : Option (Fin d)) := slice_uniform M.μ (jets i)
      (hc i) (hcomp i) (T:=T)
    choose K hK hb hi using hbounds
    let L : ℝ := ∑ i : Option (Fin d), K i
    have hL : 0 ≤ L := Finset.sum_nonneg (fun i _ => hK i)
    have one_le (i : Option (Fin d)) : K i ≤ L :=
      Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ i)
    refine ⟨L,hL,fun t ht => ⟨
      slice_mem M.μ _ J.testCont J.testCompact t,
      slice_mem M.μ _ J.timeCont J.timeCompact t,
      fun i => slice_mem M.μ _ (J.spaceCont i) (J.spaceCompact i) t,
      ?_,?_,?_⟩⟩
    · intro i x
      exact (hb (some i) (t,x)).trans (one_le (some i))
    · exact (hi none t ht).trans (one_le none)
    · intro i
      exact (hi (some i) t ht).trans (one_le (some i))
  · intro phi hphi T _
    exact (work_measurable M h phi (geometry phi hphi)).mono_measure
      (Measure.restrict_mono Icc_subset_Ici_self le_rfl)

theorem restart_of_cover (C : TranslationCover M) (h : Witness M nu a U)
    (hnu : 0 < nu) {s : ℝ} (hs : 0 ≤ s)
    (hE : O3PhysicalRestart.EnergyStart M h s) :
    ∃ h' : Witness M nu (U s) (fun t => U (t+s)),
      h'.grad = fun t => h.grad (t+s) :=
  restart_from_compact_tests M (origin M C) h hnu
    (inputs_of_jets M h (fun _ hp => compactJets_of_cover M C hp)) hs hE

end Physical

/-- Exact restart on Euclidean space, with the original velocity
and gradient, at every nonnegative energy start. -/
theorem euclidean_restart (d : ℕ) {nu : ℝ}
    {a : Field (euclidean d)} {U : ℝ → Field (euclidean d)}
    (h : Witness (euclidean d) nu a U) (hnu : 0 < nu)
    {s : ℝ} (hs : 0 ≤ s) (hE : O3PhysicalRestart.EnergyStart (euclidean d) h s) :
    ∃ h' : Witness (euclidean d) nu (U s) (fun t => U (t+s)),
      h'.grad = fun t => h.grad (t+s) := by
  letI : SFinite (euclidean d).μ := by change SFinite (volume : Measure (Vec d)); infer_instance
  letI : IsFiniteMeasureOnCompacts (euclidean d).μ := by
    change IsFiniteMeasureOnCompacts (volume : Measure (Vec d))
    infer_instance
  exact restart_of_cover (euclidean d) (euclideanCover d) h hnu hs hE

/-- Exact restart on the native periodic unit torus. -/
theorem periodic_restart (d : ℕ) {nu : ℝ}
    {a : Field (periodic d)} {U : ℝ → Field (periodic d)}
    (h : Witness (periodic d) nu a U) (hnu : 0 < nu)
    {s : ℝ} (hs : 0 ≤ s) (hE : O3PhysicalRestart.EnergyStart (periodic d) h s) :
    ∃ h' : Witness (periodic d) nu (U s) (fun t => U (t+s)),
      h'.grad = fun t => h.grad (t+s) := by
  letI : IsFiniteMeasure (periodic d).μ := by
    change IsFiniteMeasure (Measure.pi (fun _ : Fin d =>
      (AddCircle.haarAddCircle : Measure (AddCircle (1:ℝ)))))
    infer_instance
  exact restart_of_cover (periodic d) (periodicCover d) h hnu hs hE

#check @euclidean_restart
#check @periodic_restart
#check @inputs_of_jets
end
end AttackOnStokes.Bridges.O3TestRealization
