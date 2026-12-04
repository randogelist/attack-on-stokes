import Spine.Bridges.O4PeriodicBastiani
import Spine.Bridges.M5_3
import Spine.Bridges.SolenoidalLieCore

/-! # O4: exact tangent response on the periodic smooth trajectory tower

The derivative is constructed from the actual finite-loss level maps.
Its coherent membership follows by taking the closed-tower limit of
the difference quotients of the same selected solution chart.

The trace is an exact continuous linear left inverse. The smooth
tangent fibre is a closed subspace of the Fréchet graph and its
critical image completes to the bounded Hilbert response.

The final Lie transport is scoped to a bracket calibrated to the
actual physical vector-field commutator. Establishing that this
bracket takes values in the physical datum tower with continuous
dependence remains a separate native bridge; it is not assumed to be
proved by the tangent construction.

Source candidate only; no native compilation or final certification.
-/
namespace AttackOnStokes.Bridges.O4PeriodicTangent

open Set Filter
open O4PeriodicHalfLine O4PeriodicDataTower O4PeriodicTrajectoryTower
open O4PeriodicBastiani FrechetTower
open scoped Topology ContDiff InnerProductSpace Classical

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000

variable (q : ℕ)

/-- At each output level use the derivative of the actual calibrated
finite-loss map, not an arbitrary abstract tangent response. -/
def derivativeLevel {ν : ℝ} (hν : 0 < ν) (a : DataTower q) (j : ℕ) :
    DataTower q →L[ℝ] Coordinate q :=
  (fderiv ℝ (levelMap q hν j) (a.val (loss j))).comp
    (ev (down q) (loss j))

private theorem stays {ν : ℝ} (hν : 0 < ν)
    (a : DataTower q) (ha : a ∈ domain q hν) (h : DataTower q) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, a+t • h ∈ domain q hν := by
  have hc : Continuous (fun t : ℝ => a+t • h) := by fun_prop
  exact (hc.continuousAt.eventually
    ((domain_open q hν).mem_nhds (by simpa using ha))).filter_mono nhdsWithin_le_nhds

theorem derivativeLevel_limit {ν : ℝ} (hν : 0 < ν)
    (a : DataTower q) (ha : a ∈ domain q hν) (h : DataTower q) (j : ℕ) :
    Tendsto (fun t : ℝ => t⁻¹ •
      ((solutionTower q hν (a+t • h)).val j-(solutionTower q hν a).val j))
      (𝓝[≠] 0) (𝓝 (derivativeLevel q hν a j h)) := by
  have hd := (levelMap_smooth q hν a ha j).differentiableAt
    (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hl := hd.hasFDerivAt.hasLineDerivAt (v:=h.val (loss j))
  apply hl.tendsto_slope_zero.congr'
  filter_upwards [stays q hν a ha h] with t ht
  rw [levelMap_calibrated q hν _ ht j,levelMap_calibrated q hν a ha j] <;> rfl

private theorem derivative_coherent {ν : ℝ} (hν : 0 < ν)
    (a : DataTower q) (ha : a ∈ domain q hν) (h : DataTower q) :
    (fun j => derivativeLevel q hν a j h) ∈
      coherent (E:=fun _ => Coordinate q) (pathDown q) := by
  have H : Tendsto (fun t : ℝ =>
      (t⁻¹ • (solutionTower q hν (a+t • h)-solutionTower q hν a) : PathTower q).val)
      (𝓝[≠] 0) (𝓝 (fun j => derivativeLevel q hν a j h)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    exact derivativeLevel_limit q hν a ha h j
  exact (FrechetTower.closed (pathDown q)).mem_of_tendsto H
    (.of_forall fun t => (t⁻¹ •
      (solutionTower q hν (a+t • h)-solutionTower q hν a) : PathTower q).property)

/-- The actual smooth tangent lift is continuous linear in the
original Fréchet topologies, with finite losses at each seminorm. -/
def tangent {ν : ℝ} (hν : 0 < ν)
    (a : DataTower q) (ha : a ∈ domain q hν) :
    DataTower q →L[ℝ] PathTower q :=
  (ContinuousLinearMap.pi (derivativeLevel q hν a)).codRestrict
    (coherent (E:=fun _ => Coordinate q) (pathDown q))
    (derivative_coherent q hν a ha)

theorem tangent_level {ν : ℝ} (hν : 0 < ν)
    (a : DataTower q) (ha : a ∈ domain q hν) (h : DataTower q) (j : ℕ) :
    (tangent q hν a ha h).val j = derivativeLevel q hν a j h := rfl

/-- Difference quotients converge in the full coherent trajectory
topology, not merely in its level-zero Hilbert space. -/
theorem GGH_PERIODIC_FRECHET_TANGENT_DERIVATIVE {ν : ℝ} (hν : 0 < ν)
    (a : DataTower q) (ha : a ∈ domain q hν) (h : DataTower q) :
    Tendsto (fun t : ℝ => t⁻¹ •
      (solutionTower q hν (a+t • h)-solutionTower q hν a))
      (𝓝[≠] 0) (𝓝 (tangent q hν a ha h)) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro j
  exact derivativeLevel_limit q hν a ha h j

theorem tangent_trace {ν : ℝ} (hν : 0 < ν)
    (a : DataTower q) (ha : a ∈ domain q hν) (h : DataTower q) :
    towerTrace q (tangent q hν a ha h) = h := by
  have H := (towerTrace q).continuous.continuousAt.tendsto.comp
    (GGH_PERIODIC_FRECHET_TANGENT_DERIVATIVE q hν a ha h)
  apply tendsto_nhds_unique H
  apply tendsto_const_nhds.congr'
  filter_upwards [stays q hν a ha h,self_mem_nhdsWithin] with t ht h0
  have hn : t ≠ 0 := h0
  change h = towerTrace q (t⁻¹ •
    (solutionTower q hν (a+t • h)-solutionTower q hν a))
  rw [map_smul,map_sub,solutionTower_trace q hν _ ht,
    solutionTower_trace q hν a ha,add_sub_cancel_left,smul_smul,
    inv_mul_cancel₀ hn,one_smul]

/-- Joint continuity of the tangent in the admitted base and smooth
direction, in all graph seminorms simultaneously. -/
theorem tangent_joint {ν : ℝ} (hν : 0 < ν) :
    Continuous (fun z : (domain q hν) × DataTower q =>
      tangent q hν z.1.val z.1.property z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro j
  have h1 := (levelMap_smooth q hν z.1.val z.1.property j).continuousAt_fderiv
    (by simp : (∞ : ℕ∞ω) ≠ 0)
  have b : Continuous (fun w : (domain q hν) × DataTower q =>
      w.1.val.val (loss j)) :=
    (ev (down q) (loss j)).continuous.comp
      (continuous_subtype_val.comp continuous_fst)
  have v : Continuous (fun w : (domain q hν) × DataTower q =>
      w.2.val (loss j)) :=
    (ev (down q) (loss j)).continuous.comp continuous_snd
  exact ((h1.comp b.continuousAt).clm_apply v.continuousAt).tendsto

/-- The actual critical component is the bounded linearized inverse
response of the registered global graph. -/
theorem tangent_base {ν : ℝ} (hν : 0 < ν)
    (a : DataTower q) (ha : a ∈ domain q hν) (h : DataTower q) :
    (tangent q hν a ha h).val 0 =
      O4PeriodicAtlas.tangent q hν (a.val 0) (h.val 0) := by
  change fderiv ℝ (O4PeriodicAtlas.chart q hν) (a.val 0) (h.val 0) = _
  rw [((O4PeriodicAtlas.GGH_PERIODIC_HALF_LINE_LOCAL_ATLAS q hν).2
    (a.val 0) ha).2.1.fderiv]

abbrev TangentFibre {ν : ℝ} (hν : 0 < ν)
    (a : DataTower q) (ha : a ∈ domain q hν) :=
  (tangent q hν a ha).range

/-- The smooth tangent fibre carries its own subspace topology inside
the all-order trajectory graph; trace is its continuous inverse. -/
def tangentEquiv {ν : ℝ} (hν : 0 < ν)
    (a : DataTower q) (ha : a ∈ domain q hν) :
    DataTower q ≃L[ℝ] TangentFibre q hν a ha where
  toFun h := ⟨tangent q hν a ha h,⟨h,rfl⟩⟩
  invFun v := towerTrace q v.val
  left_inv := tangent_trace q hν a ha
  right_inv v := by
    obtain ⟨h,hh⟩ := v.property
    apply Subtype.ext
    have e : tangent q hν a ha h = v.val := hh
    calc
      tangent q hν a ha (towerTrace q v.val) =
        tangent q hν a ha (towerTrace q (tangent q hν a ha h)) :=
        congrArg (fun w => tangent q hν a ha (towerTrace q w)) e.symm
      _ = tangent q hν a ha h := by rw [tangent_trace]
      _ = v.val := e
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  continuous_toFun := (tangent q hν a ha).continuous.subtype_mk _
  continuous_invFun := (towerTrace q).continuous.comp continuous_subtype_val

theorem tangent_closed {ν : ℝ} (hν : 0 < ν)
    (a : DataTower q) (ha : a ∈ domain q hν) :
    IsClosed (range (tangent q hν a ha)) := by
  have left : Function.LeftInverse (towerTrace q) (tangent q hν a ha) :=
    tangent_trace q hν a ha
  exact (left.isClosedEmbedding (towerTrace q).continuous
    (tangent q hν a ha).continuous).isClosed_range

theorem critical_data_dense :
    Dense (range (ev (down q) 0)) := by
  apply (O4PeriodicPhysicalData.physical_trace_dense q).mono
  rintro _ ⟨v,rfl⟩
  exact ⟨encodeTower q v,encodeLevel_zero q v⟩

/-- Critical completion of the *actual* smooth tangent fibre, by the
native M6.2 trace splitting and physical smooth datum density. -/
theorem GGH_PERIODIC_TANGENT_HILBERT_COMPLETION {ν : ℝ} (hν : 0 < ν)
    (a : DataTower q) (ha : a ∈ domain q hν) :
    closure ((ev (pathDown q) 0) '' range (tangent q hν a ha)) =
      range (O4PeriodicAtlas.tangent q hν (a.val 0)) ∧
    IsClosed (range (O4PeriodicAtlas.tangent q hν (a.val 0))) := by
  have e : (ev (pathDown q) 0) '' range (tangent q hν a ha) =
      (O4PeriodicAtlas.tangent q hν (a.val 0)) '' range (ev (down q) 0) := by
    ext z
    constructor
    · rintro ⟨_,⟨h,rfl⟩,rfl⟩
      exact ⟨h.val 0,⟨h,rfl⟩,(tangent_base q hν a ha h).symm⟩
    · rintro ⟨_,⟨h,rfl⟩,rfl⟩
      exact ⟨tangent q hν a ha h,⟨h,rfl⟩,tangent_base q hν a ha h⟩
  rw [e]
  exact O4PeriodicAtlas.tangent_range q hν (a.val 0)
    (range (ev (down q) 0)) (critical_data_dense q)

def metric {ν : ℝ} (hν : 0 < ν)
    (a : DataTower q) (ha : a ∈ domain q hν) (h k : DataTower q) : ℝ :=
  ⟪(tangent q hν a ha h).val 0,(tangent q hν a ha k).val 0⟫_ℝ

/-- The metric is the original critical Stokes Hilbert metric on the
smooth tangent image. Its lower bound uses the exact trace identity. -/
theorem metric_bounds {ν : ℝ} (hν : 0 < ν)
    (a : DataTower q) (ha : a ∈ domain q hν) (h : DataTower q) :
    ‖h.val 0‖^2 ≤ metric q hν a ha h h ∧
    metric q hν a ha h h ≤
      ‖O4PeriodicAtlas.tangent q hν (a.val 0)‖^2*‖h.val 0‖^2 := by
  unfold metric
  rw [tangent_base q hν a ha h]
  exact M5_3.criticalMetricBounds (O4PeriodicGraph.stokesData q hν)
    (O4PeriodicAtlas.tangent q hν (a.val 0))
    ((O4PeriodicAtlas.GGH_PERIODIC_HALF_LINE_LOCAL_ATLAS q hν).2
      (a.val 0) ha).2.2.2 (h.val 0)

theorem metric_joint {ν : ℝ} (hν : 0 < ν) :
    Continuous (fun z : (domain q hν) × (DataTower q × DataTower q) =>
      metric q hν z.1.val z.1.property z.2.1 z.2.2) := by
  let L := ev (pathDown q) 0
  have C := L.continuous.comp (tangent_joint q hν)
  exact (C.comp (continuous_fst.prodMk
    (continuous_fst.comp continuous_snd))).inner
    (C.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

/-- Physical lift of a datum tower to the periodic vector field on the
covering Euclidean space, with the original D2 synthesis. -/
abbrev Space := ModifiedNSE.Periodic.Space (q+2)

def physicalLift : DataTower q →ₗ[ℝ] (Space q → Space q) where
  toFun a x := (decodeTower q a).val (ModifiedNSE.Periodic.quotientPoint x)
  map_add' a b := by
    have h := (GGH_PERIODIC_COFINAL_DATUM_LINEAR_EQUIV q).symm.map_add a b
    change decodeTower q (a+b) = decodeTower q a+decodeTower q b at h
    funext x
    rw [h] <;> rfl
  map_smul' c a := by
    have h := (GGH_PERIODIC_COFINAL_DATUM_LINEAR_EQUIV q).symm.map_smul c a
    change decodeTower q (c • a) = c • decodeTower q a at h
    funext x
    rw [h]
    rfl

theorem physicalLift_smooth (a : DataTower q) :
    ContDiff ℝ ∞ (physicalLift q a) :=
  (decodeTower q a).property.1

theorem physicalLift_injective : Function.Injective (physicalLift q) := by
  intro a b h
  apply (GGH_PERIODIC_COFINAL_DATUM_LINEAR_EQUIV q).symm.injective
  change decodeTower q a = decodeTower q b
  apply Subtype.ext
  funext x
  have hex (i : Fin (q+2)) : ∃ r : ℝ, (r : AddCircle (1:ℝ)) = x i :=
    QuotientAddGroup.mk_surjective (x i)
  choose r hr using hex
  let y : Space q := WithLp.toLp 2 r
  have ey : ModifiedNSE.Periodic.quotientPoint y = x := funext hr
  have H := congrFun h y
  change (decodeTower q a).val (ModifiedNSE.Periodic.quotientPoint y) =
    (decodeTower q b).val (ModifiedNSE.Periodic.quotientPoint y) at H
  rwa [ey] at H

/-- Remaining native Lie-core calibration: the bracket is precisely
the physical differential commutator and is continuous in the
original Fréchet topology. No arbitrary bracket may be substituted. -/
structure PhysicalBracket where
  bracket : DataTower q → DataTower q → DataTower q
  physical : ∀ h k, physicalLift q (bracket h k) =
    VectorField.lieBracket ℝ (physicalLift q h) (physicalLift q k)
  continuous : Continuous (fun p : DataTower q × DataTower q => bracket p.1 p.2)

namespace PhysicalBracket
variable (B : PhysicalBracket q)

theorem add_left (h k l : DataTower q) :
    B.bracket (h+k) l = B.bracket h l+B.bracket k l := by
  apply physicalLift_injective q
  simp only [B.physical,map_add]
  funext x
  exact VectorField.lieBracket_add_left
    ((physicalLift_smooth q h).differentiable (by simp) x)
    ((physicalLift_smooth q k).differentiable (by simp) x)

theorem add_right (h k l : DataTower q) :
    B.bracket h (k+l) = B.bracket h k+B.bracket h l := by
  apply physicalLift_injective q
  simp only [B.physical,map_add]
  funext x
  exact VectorField.lieBracket_add_right
    ((physicalLift_smooth q k).differentiable (by simp) x)
    ((physicalLift_smooth q l).differentiable (by simp) x)

theorem self (h : DataTower q) : B.bracket h h = 0 := by
  apply physicalLift_injective q
  rw [B.physical,map_zero,VectorField.lieBracket_self]

theorem leibniz (h k l : DataTower q) :
    B.bracket h (B.bracket k l) =
      B.bracket (B.bracket h k) l+B.bracket k (B.bracket h l) := by
  apply physicalLift_injective q
  simp only [B.physical,map_add]
  funext x
  exact VectorField.leibniz_identity_lieBracket
    (by simp; exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top) :
      minSmoothness ℝ 2 ≤ ∞)
    (physicalLift_smooth q h).contDiffAt (physicalLift_smooth q k).contDiffAt
    (physicalLift_smooth q l).contDiffAt

theorem smul_right (c : ℝ) (h k : DataTower q) :
    B.bracket h (c • k) = c • B.bracket h k := by
  apply physicalLift_injective q
  simp only [B.physical,map_smul]
  funext x
  change VectorField.lieBracket ℝ (physicalLift q h)
    (fun y => c • physicalLift q k y) x = _
  rw [VectorField.lieBracket_smul_right (f:=fun _ => c)
    differentiableAt_const ((physicalLift_smooth q k).differentiable (by simp) x)] <;> simp

/-- Derive the real Lie structure from the literal physical commutator,
not from any assumed Lie operation on the admitted nonlinear set. -/
@[instance_reducible] def lieRing : LieRing (DataTower q) where
  toAddCommGroup := inferInstance
  bracket := B.bracket
  add_lie := B.add_left
  lie_add := B.add_right
  lie_self := B.self
  leibniz_lie := B.leibniz

end PhysicalBracket

/-- Conditional only on the remaining native physical bracket
calibration, the actual tangent fibre acquires the continuous Lie
bracket and adjoint commutator identity through its exact trace. -/
theorem GGH_PERIODIC_TANGENT_LIE_TRANSPORT {ν : ℝ} (hν : 0 < ν)
    (B : PhysicalBracket q) (a : DataTower q) (ha : a ∈ domain q hν) :
    let e := tangentEquiv q hν a ha
    let b := fun x y : TangentFibre q hν a ha => e (B.bracket (e.symm x) (e.symm y))
    Continuous (fun p : TangentFibre q hν a ha × TangentFibre q hν a ha =>
      b p.1 p.2) ∧
    (∀ x y z, b x (b y z)-b y (b x z) = b (b x y) z) ∧
    ∀ h k, b (e h) (e k) = e (B.bracket h k) := by
  letI : LieRing (DataTower q) := B.lieRing
  let e := tangentEquiv q hν a ha
  let b := fun x y : TangentFibre q hν a ha => e ⁅e.symm x,e.symm y⁆
  have H := M5_3.smoothAdjointTransport e.toHomeomorph B.continuous
  refine ⟨H.1,?_,?_⟩
  · intro x y z
    apply e.symm.injective
    rw [map_sub]
    exact H.2 x y z
  · intro h k
    simp [b,e]

#check @GGH_PERIODIC_FRECHET_TANGENT_DERIVATIVE
#check @tangent_trace
#check @tangentEquiv
#check @GGH_PERIODIC_TANGENT_HILBERT_COMPLETION
#check @metric_joint
#check @GGH_PERIODIC_TANGENT_LIE_TRANSPORT

end
end AttackOnStokes.Bridges.O4PeriodicTangent
