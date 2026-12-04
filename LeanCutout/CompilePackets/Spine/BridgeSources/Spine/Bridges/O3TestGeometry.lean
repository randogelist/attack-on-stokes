import Spine.Bridges.O3CompactPairingBounds
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Constructions
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Support

/-! O3.3: geometric compact-test jets on the two physical domains.

The derivative fields are precisely those in the native weak equation.
The periodic argument descends continuity from the open quotient of the
Euclidean cover, without choosing a discontinuous fundamental-domain
representative. Compact support is retained by differentiation.
Candidate source, not a native work-pass receipt.
-/
namespace AttackOnStokes.Bridges.O3TestGeometry
open MeasureTheory Set Filter Function Topology
open scoped ENNReal Topology ContDiff InnerProductSpace
open D3_QFB.EnergyPath

noncomputable section
set_option autoImplicit false

section Cover
variable {d : ℕ} {Omega : Type*} [MeasurableSpace Omega] [TopologicalSpace Omega]
    (M : Space d Omega)

def timeJet (phi : Velocity (d:=d) (Ω:=Omega)) (z : ℝ × Omega) : Vec d :=
  deriv (fun r => phi r z.2) z.1

def spaceJet (phi : Velocity (d:=d) (Ω:=Omega)) (i : Fin d)
    (z : ℝ × Omega) : Vec d :=
  dx M (phi z.1) i z.2

/-- A cover realizes the translations used by the physical weak equation. -/
structure TranslationCover where
  q : Vec d → Omega
  openQuotient : IsOpenQuotientMap q
  translate_eq : ∀ x y, M.translate (q x) y = q (x+y)

variable (C : TranslationCover M)

theorem origin : ∀ x : Omega, M.translate x 0 = x := by
  intro x
  obtain ⟨y,rfl⟩ := C.openQuotient.surjective x
  rw [C.translate_eq,add_zero]

def lift (phi : Velocity (d:=d) (Ω:=Omega)) (z : ℝ × Vec d) : Vec d :=
  phi z.1 (C.q z.2)

theorem lift_smooth {phi : Velocity (d:=d) (Ω:=Omega)} (hphi : weakTest M phi) :
    ContDiff ℝ ∞ (lift M C phi) := by
  have h := hphi.2.1 (C.q 0)
  simpa only [C.translate_eq,zero_add,lift] using h

private theorem product_cover :
    IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) C.q) :=
  IsOpenQuotientMap.prodMap IsOpenQuotientMap.id C.openQuotient

theorem continuous_test {phi : Velocity (d:=d) (Ω:=Omega)}
    (hphi : weakTest M phi) : Continuous (Function.uncurry phi) :=
  (product_cover M C).isQuotientMap.continuous_iff.mpr
    (lift_smooth M C hphi).continuous

private theorem time_readout {phi : Velocity (d:=d) (Ω:=Omega)}
    (hphi : weakTest M phi) (t : ℝ) (x : Vec d) :
    timeJet phi (t,C.q x) =
      fderiv ℝ (lift M C phi) (t,x) (1,0) := by
  have hf := ((lift_smooth M C hphi).differentiable (by simp) (t,x)).hasFDerivAt
  have hg : HasDerivAt (fun r : ℝ => (r,x)) (1,0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (hf.comp_hasDerivAt hg).deriv

private theorem space_readout {phi : Velocity (d:=d) (Ω:=Omega)}
    (hphi : weakTest M phi) (i : Fin d) (t : ℝ) (x : Vec d) :
    spaceJet M phi i (t,C.q x) =
      fderiv ℝ (lift M C phi) (t,x) (0,EuclideanSpace.single i 1) := by
  let e : Vec d := EuclideanSpace.single i 1
  have he : HasDerivAt (fun r : ℝ => x+r • e) e 0 := by
    simpa only [zero_add] using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add x
  have hg : HasDerivAt (fun r : ℝ => (t,x+r • e)) (0,e) 0 :=
    (hasDerivAt_const (0:ℝ) t).prodMk he
  have hf := ((lift_smooth M C hphi).differentiable (by simp) (t,x)).hasFDerivAt
  have hd := hf.comp_hasDerivAt_of_eq hg (by simp)
  simpa only [spaceJet,dx,C.translate_eq,lift,Function.comp_def,e] using hd.deriv

theorem continuous_timeJet {phi : Velocity (d:=d) (Ω:=Omega)}
    (hphi : weakTest M phi) : Continuous (timeJet phi) := by
  apply (product_cover M C).isQuotientMap.continuous_iff.mpr
  have hc : Continuous (fun z : ℝ × Vec d =>
      fderiv ℝ (lift M C phi) z (1,0)) :=
    ((lift_smooth M C hphi).continuous_fderiv (by simp)).clm_apply continuous_const
  convert hc using 1
  funext z
  exact time_readout M C hphi z.1 z.2

theorem continuous_spaceJet {phi : Velocity (d:=d) (Ω:=Omega)}
    (hphi : weakTest M phi) (i : Fin d) : Continuous (spaceJet M phi i) := by
  apply (product_cover M C).isQuotientMap.continuous_iff.mpr
  have hc : Continuous (fun z : ℝ × Vec d =>
      fderiv ℝ (lift M C phi) z (0,EuclideanSpace.single i 1)) :=
    ((lift_smooth M C hphi).continuous_fderiv (by simp)).clm_apply continuous_const
  convert hc using 1
  funext z
  exact space_readout M C hphi i z.1 z.2

/-- Differentiation does not enlarge the spacetime support of a physical
compact test. No global section of the torus quotient is needed. -/
theorem timeJet_support {phi : Velocity (d:=d) (Ω:=Omega)} :
    support (timeJet phi) ⊆ tsupport (Function.uncurry phi) := by
  intro z hz
  by_contra hn
  have hzero : (Function.uncurry phi) =ᶠ[𝓝 z] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hn
  have hm : Tendsto (fun r : ℝ => (r,z.2)) (𝓝 z.1) (𝓝 z) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hv : (fun r => phi r z.2) =ᶠ[𝓝 z.1] 0 :=
    hzero.comp_tendsto hm
  have hd : timeJet phi z = 0 := by
    unfold timeJet
    rw [hv.deriv_eq]
    simp
  exact hz hd

theorem spaceJet_support {phi : Velocity (d:=d) (Ω:=Omega)} (i : Fin d) :
    support (spaceJet M phi i) ⊆ tsupport (Function.uncurry phi) := by
  intro z hz
  by_contra hn
  obtain ⟨x,hx⟩ := C.openQuotient.surjective z.2
  have hzero : (Function.uncurry phi) =ᶠ[𝓝 z] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hn
  have hc : Continuous (fun r : ℝ =>
      (z.1,C.q (x+r • EuclideanSpace.single i 1))) :=
    continuous_const.prodMk (C.openQuotient.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const)))
  have hm : Tendsto (fun r : ℝ =>
      (z.1,C.q (x+r • EuclideanSpace.single i 1))) (𝓝 0) (𝓝 z) := by
    simpa only [zero_smul,add_zero,hx] using
      (hc.continuousAt (x := (0:ℝ)))
  have hv : (fun r : ℝ =>
      phi z.1 (M.translate z.2 (r • EuclideanSpace.single i 1))) =ᶠ[𝓝 0] 0 := by
    rw [← hx]
    simpa only [C.translate_eq] using hzero.comp_tendsto hm
  have hd : spaceJet M phi i z = 0 := by
    unfold spaceJet dx
    rw [hv.deriv_eq]
    simp
  exact hz hd

structure CompactJets (phi : Velocity (d:=d) (Ω:=Omega)) : Prop where
  testCont : Continuous (Function.uncurry phi)
  testCompact : HasCompactSupport (Function.uncurry phi)
  timeCont : Continuous (timeJet phi)
  timeCompact : HasCompactSupport (timeJet phi)
  spaceCont : ∀ i, Continuous (spaceJet M phi i)
  spaceCompact : ∀ i, HasCompactSupport (spaceJet M phi i)

theorem compactJets_of_cover [T2Space Omega]
    {phi : Velocity (d:=d) (Ω:=Omega)} (hphi : weakTest M phi) :
    CompactJets M phi := by
  have hc : IsCompact (tsupport (Function.uncurry phi)) := hphi.1
  exact ⟨continuous_test M C hphi,hphi.1,
    continuous_timeJet M C hphi,
    HasCompactSupport.of_support_subset_isCompact hc timeJet_support,
    continuous_spaceJet M C hphi,
    fun i => HasCompactSupport.of_support_subset_isCompact hc
      (spaceJet_support M C i)⟩
end Cover

def euclideanCover (d : ℕ) : TranslationCover (euclidean d) where
  q := id
  openQuotient := IsOpenQuotientMap.id
  translate_eq := fun _ _ => rfl

/-- The actual map from the Euclidean cover to the native unit torus. -/
def quotientPoint (d : ℕ) (x : Vec d) : UnitAddTorus (Fin d) :=
  fun i => (x i : AddCircle (1:ℝ))

theorem quotient_open (d : ℕ) : IsOpenQuotientMap (quotientPoint d) := by
  have hcoord (i : Fin d) :
      IsOpenQuotientMap (fun x : ℝ => (x : AddCircle (1:ℝ))) :=
    QuotientAddGroup.isOpenQuotientMap_mk (AddSubgroup.zmultiples (1:ℝ))
  exact (IsOpenQuotientMap.piMap hcoord).comp
    (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isOpenQuotientMap

def periodicCover (d : ℕ) : TranslationCover (periodic d) where
  q := quotientPoint d
  openQuotient := quotient_open d
  translate_eq := by
    intro x y
    funext i
    change (x i : AddCircle (1:ℝ))+(y i : AddCircle (1:ℝ)) =
      ((x+y) i : AddCircle (1:ℝ))
    rw [PiLp.add_apply, AddCircle.coe_add]

theorem euclidean_compactJets (d : ℕ)
    {phi : Velocity (d:=d) (Ω:=Vec d)} (hphi : weakTest (euclidean d) phi) :
    CompactJets (euclidean d) phi :=
  compactJets_of_cover (euclidean d) (euclideanCover d) hphi

theorem periodic_compactJets (d : ℕ)
    {phi : Velocity (d:=d) (Ω:=UnitAddTorus (Fin d))}
    (hphi : weakTest (periodic d) phi) : CompactJets (periodic d) phi :=
  compactJets_of_cover (periodic d) (periodicCover d) hphi

#check @euclidean_compactJets
#check @periodic_compactJets
end
end AttackOnStokes.Bridges.O3TestGeometry
