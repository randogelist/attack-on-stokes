import XRegular.QFACalibratedContinuation
import XRegular.QFAFiniteTimeTests
import XRegular.QFAMildResidual
import XRegular.QFATransportLimit
import XRegular.QFAWeakCrossTest

/-! Typed comparison edges of the Bottom-Up QFA3 subspine.
C01, C03, C04 and C05 remain explicit analytic hypotheses until their own
proofs are verified. The exact work/relative-balance receiving implications
are constructed here, with no global regularity hypothesis or axiom. -/

namespace AttackOnStokes.QFAEquivalence3.BottomUp

open Set Filter MeasureTheory MethbokeAddon.QuasiFeffermanA
open QFA.Representation
open scoped ENNReal Interval Topology

noncomputable section

/-- The actual test field and its actual three directional derivatives
are retained in the native H¹ graph. -/
structure TestGraphCalibration where
  graph : SpatialMomentumTest → PhysicalH1Sigma
  velocity : ∀ f, (graph f).val 0 = f.toSpatialL2
  gradient : ∀ f (j : Fin 3),
    (⇑((graph f).val j.succ)) =ᵐ[volume]
      (fun x : Space => fderiv ℝ f.value x (coordinateVector j))

/-- C01. Density is not part of the definition of the test graph. -/
def C01 (g : TestGraphCalibration) : Prop :=
  DenseRange g.graph ∧ 0 ∈ range g.graph

/-- Read the native H¹ mild window in the exact graph used by comparison. -/
abbrev state {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) := restartWindowState w.path

abbrev vel {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) (t : ℝ) : SpatialL2 := (state w t).val 0

abbrev grad {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) (t : ℝ) (j : Fin 3) : SpatialL2 :=
  (state w t).val j.succ

/-- Exactly the residual/primitive already constructed for the actual mild
window; the same q is carried through all later edges. -/
def MildRate {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) (q : ℝ → SpatialL2) : Prop :=
  MemLp q 2 (volume.restrict (Ioc 0 w.duration)) ∧
  (∀ t ∈ Icc (0 : ℝ) w.duration,
    w.velocity t = d.val 0 + ∫ s in (0 : ℝ)..t, q s) ∧
  ∀ᵐ t ∂volume.restrict (Ioc 0 w.duration),
    HasDerivAt w.velocity (q t) t ∧
    ∀ z : PhysicalH1Sigma,
      inner ℝ (q t) (z.val 0) +
      inner ℝ (restartConvection w.path w.path t) (z.val 0) +
      ν * ∑ j : Fin 3, inner ℝ
        ((w.path.val.1 (projIcc 0 w.duration w.duration_pos.le t)).val j.succ)
        (z.val j.succ) = 0

theorem edge_mild_rate {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) : ∃ q, MildRate w q :=
  h1_mild_window_residual w

/-- C03 output. One moving-test sequence in the H¹ graph and L²-time
velocity derivative. Prefix AC and endpoint convergence are retained
explicitly so the existing finiteTestWork theorem can be consumed without
another choice of approximating sequence. They follow from the proposed
Steklov or polygonal construction, not from assumptions on the weak path. -/
structure MovingTests (g : TestGraphCalibration) (T : ℝ)
    (V : ℝ → PhysicalH1Sigma) (q : ℝ → SpatialL2) where
  count : ℕ → ℕ
  tests : (k : ℕ) → Fin (count k) → SpatialMomentumTest
  coeff : (k : ℕ) → Fin (count k) → ℝ → ℝ
  ac_prefix : ∀ r ∈ Ioc (0 : ℝ) T, ∀ k i,
    AbsolutelyContinuousOnInterval (coeff k i) 0 r
  uniform_graph : TendstoUniformlyOn
    (fun k t => ∑ i, coeff k i t • g.graph (tests k i)) V atTop (Icc 0 T)
  endpoint : ∀ t ∈ Icc (0 : ℝ) T,
    Tendsto (fun k => finiteTestVelocity (tests k) (coeff k) t)
      atTop (𝓝 ((V t).val 0))
  derivative : Tendsto
    (fun k => eLpNorm
      (fun t => (∑ i, deriv (coeff k i) t • (tests k i).toSpatialL2) - q t)
      2 (volume.restrict (Ioc 0 T))) atTop (𝓝 0)

/-- C03s is a real analytic bridge. A C01 proof does not by itself
establish this proposition. -/
def C03 (g : TestGraphCalibration) : Prop :=
  ∀ ν (hν : 0 < ν) (d : PhysicalH1Sigma) (w : H1MildWindow hν d)
    (q : ℝ → SpatialL2), MildRate w q →
      Nonempty (MovingTests g w.duration (state w) q)

/-- Native full-volume convection, keeping both weak velocity factors
fixed and the moving derivative in the middle. -/
def transport (b : SpatialL2) (D : Fin 3 → SpatialL2) (c : SpatialL2) : ℝ :=
  ∫ x : Space, inner ℝ
    (∑ j : Fin 3, inner ℝ (b x) (coordinateVector j) • D j x) (c x)

def mixedGradient {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) (G : WeakGradient) (t : ℝ) : ℝ :=
  ∑ j : Fin 3, inner ℝ (grad w t j) (G t j)

def actualWork {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) (q : ℝ → SpatialL2)
    (u : Velocity) (G : WeakGradient) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r,
    inner ℝ (u t) (q t) + transport (u t) (grad w t) (u t) -
      ν * mixedGradient w G t

/-- Actual time-integrability of the three weak work terms. -/
def WorkIntegrability {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) (q : ℝ → SpatialL2)
    (u : Velocity) (G : WeakGradient) : Prop :=
  (IntervalIntegrable (fun t => inner ℝ (u t) (q t)) volume 0 w.duration) ∧
  (IntervalIntegrable (fun t => transport (u t) (grad w t) (u t)) volume 0 w.duration) ∧
  IntervalIntegrable (mixedGradient w G) volume 0 w.duration

/-- C04s. Genuine integrability and convergence of the moving-test work
to the actual work, rather than only convergence to endpoint pairings. -/
def C04 (g : TestGraphCalibration) : Prop :=
  ∀ ν (hν : 0 < ν) (d : PhysicalH1Sigma) (w : H1MildWindow hν d)
    (q : ℝ → SpatialL2), MildRate w q →
    ∀ u G, LerayHopf ν (d.val 0) u G →
    ∀ (m : MovingTests g w.duration (state w) q),
      WorkIntegrability w q u G ∧
      ∀ r ∈ Ioc (0 : ℝ) w.duration,
        Tendsto (fun k => finiteTestWork ν r u G (m.tests k) (m.coeff k))
          atTop (𝓝 (actualWork w q u G r))

def CrossIdentity {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) (q : ℝ → SpatialL2)
    (u : Velocity) (G : WeakGradient) : Prop :=
  ∀ r ∈ Ioc (0 : ℝ) w.duration,
    inner ℝ (u r) (vel w r) - inner ℝ (d.val 0) (vel w 0) =
      actualWork w q u G r

/-- Existing source theorem identifies every prefix work limit. Only the
analytic C04 limit is still an input. -/
theorem edge_cross_identity {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) (q : ℝ → SpatialL2)
    {u : Velocity} {G : WeakGradient} (hu : LerayHopf ν (d.val 0) u G)
    {g : TestGraphCalibration}
    (m : MovingTests g w.duration (state w) q)
    (lim : ∀ r ∈ Ioc (0 : ℝ) w.duration,
      Tendsto (fun k => finiteTestWork ν r u G (m.tests k) (m.coeff k))
        atTop (𝓝 (actualWork w q u G r))) :
    CrossIdentity w q u G := by
  intro r hr
  have h0 : (0 : ℝ) ∈ Icc 0 w.duration := ⟨le_rfl,w.duration_pos.le⟩
  have hr' : r ∈ Icc 0 w.duration := ⟨hr.1.le,hr.2⟩
  have source := hu.tendsto_finiteTestWork hν.le hr.1 m.tests m.coeff
    (m.ac_prefix r hr) (m.endpoint 0 h0) (m.endpoint r hr')
  exact tendsto_nhds_unique source (lim r hr)

/-- C05 kinetic identity, for the mild path itself (not an assumed LH
witness). -/
def KineticIdentity {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) : Prop :=
  ∀ r ∈ Ioc (0 : ℝ) w.duration,
    velocityEnergy (vel w r) +
      2 * ν * (∫ t in (0 : ℝ)..r, gradientEnergy (grad w t)) =
      velocityEnergy (d.val 0)

def C05Kinetic : Prop :=
  ∀ ν (hν : 0 < ν) (d : PhysicalH1Sigma) (w : H1MildWindow hν d),
    KineticIdentity w

/-- C05 signed residual cancellation after the cross identity. This is the
exact signed work equality from the weak momentum, mild residual and
solenoidal skew symmetry. The gradients and velocity error are native. -/
def SignedCrossIdentity {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) (u : Velocity) (G : WeakGradient) : Prop :=
  ∀ r ∈ Ioc (0 : ℝ) w.duration,
    inner ℝ (u r) (vel w r) - velocityEnergy (d.val 0) =
      (∫ t in (0 : ℝ)..r, restartTransportPairing w.path
        (fun s => u s - vel w s) t) -
      2 * ν * (∫ t in (0 : ℝ)..r, mixedGradient w G t)

def C05Signed : Prop :=
  ∀ ν (hν : 0 < ν) (d : PhysicalH1Sigma) (w : H1MildWindow hν d)
    (q : ℝ → SpatialL2), MildRate w q →
      ∀ u G, LerayHopf ν (d.val 0) u G →
        WorkIntegrability w q u G → CrossIdentity w q u G → SignedCrossIdentity w u G

/-- Keep the integrated gradient polarization explicit; its proof must
supply integrability and is a separate elementary analytic adapter. -/
def GradientPolarization {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) (G : WeakGradient) : Prop :=
  ∀ r ∈ Ioc (0 : ℝ) w.duration,
    (∫ t in (0 : ℝ)..r, gradientEnergy (fun j => G t j - grad w t j)) =
      (∫ t in (0 : ℝ)..r, gradientEnergy (G t)) +
      (∫ t in (0 : ℝ)..r, gradientEnergy (grad w t)) -
      2 * (∫ t in (0 : ℝ)..r, mixedGradient w G t)

def C05Polarization : Prop :=
  ∀ ν (hν : 0 < ν) (d : PhysicalH1Sigma) (w : H1MildWindow hν d)
    (u : Velocity) (G : WeakGradient), LerayHopf ν (d.val 0) u G →
      GradientPolarization w G

/-- C05p, pointwise gradient polarization in the exact graph coordinates. -/
theorem edge_gradient_polarization_pointwise (g d : Fin 3 → SpatialL2) :
    gradientEnergy (fun j => g j - d j) =
      gradientEnergy g + gradientEnergy d - 2 * ∑ j, inner ℝ (d j) (g j) := by
  simp only [gradientEnergy, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [norm_sub_sq_real, real_inner_comm (g j) (d j)] <;> ring

set_option maxHeartbeats 1000000 in
/-- C05p, the integrated identity. The actual weak gradient and each
mild graph coordinate are in time L² on every prefix. Consequently
the mixed inner products and both energy terms are integrable; no
linearity of the integral on nonintegrable functions is used.
The state-continuity and norm-bound proofs follow RelativeTransport. -/
theorem edge_C05Polarization : C05Polarization := by
  intro ν hν d w u G hu r hr
  let μ : Measure ℝ := volume.restrict (Ioc 0 r)
  have heq : (volume : Measure ℝ).restrict (Ioo 0 r) = μ :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have hg (j : Fin 3) : MemLp (fun t => G t j) 2 μ := by
    have h := hu.gradient_memLp r hr.1 j
    rw [heq] at h
    exact h
  have hc (j : Fin 3) : ContinuousOn (fun t => grad w t j) (Icc 0 w.duration) := by
    let P : PhysicalH1Sigma →L[ℝ] SpatialL2 :=
      (PiLp.proj 2 (fun _ : Fin 4 => SpatialL2) j.succ).comp
        physicalH1SigmaGraph.toSubmodule.subtypeL
    rw [continuousOn_iff_continuous_restrict]
    change Continuous (fun t : Icc (0 : ℝ) w.duration =>
      (restartWindowState w.path t.val).val j.succ)
    simp only [restartWindowState, dif_pos (Subtype.prop _)]
    exact P.continuous.comp w.path.val.1.continuous
  have sub : Ioc (0 : ℝ) r ⊆ Icc 0 w.duration :=
    fun t ht => ⟨ht.1.le, ht.2.trans hr.2⟩
  have hw (j : Fin 3) : MemLp (fun t => grad w t j) 2 μ := by
    apply MemLp.of_bound
      ((hc j).mono sub |>.aestronglyMeasurable_of_isSeparable
        measurableSet_Ioc (.of_separableSpace _)) ‖w.path‖
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc (a := (0 : ℝ)) (b := r))] with t ht
    have ht' := sub ht
    change ‖(restartWindowState w.path t).val j.succ‖ ≤ ‖w.path‖
    rw [restartWindowState, dif_pos ht']
    exact (PiLp.norm_apply_le (w.path.val.1 ⟨t,ht'⟩).val j.succ).trans
      ((w.path.val.1.norm_coe_le_norm ⟨t,ht'⟩).trans (norm_fst_le w.path.val))
  have iG : IntervalIntegrable (fun t => gradientEnergy (G t)) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le]
    exact integrable_finsetSum Finset.univ (fun j _ =>
      (memLp_two_iff_integrable_sq_norm (hg j).aestronglyMeasurable).mp (hg j))
  have iD : IntervalIntegrable (fun t => gradientEnergy (grad w t)) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le]
    exact integrable_finsetSum Finset.univ (fun j _ =>
      (memLp_two_iff_integrable_sq_norm (hw j).aestronglyMeasurable).mp (hw j))
  have iM : IntervalIntegrable (mixedGradient w G) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le]
    unfold mixedGradient
    apply integrable_finsetSum
    intro j _
    apply ((hw j).norm.integrable_mul (hg j).norm).mono'
      ((hw j).aestronglyMeasurable.inner (hg j).aestronglyMeasurable)
    exact .of_forall fun t => norm_inner_le_norm (grad w t j) (G t j)
  calc
    _ = ∫ t in (0 : ℝ)..r,
        gradientEnergy (G t) + gradientEnergy (grad w t) -
          2 * mixedGradient w G t := by
      apply intervalIntegral.integral_congr
      intro t _
      exact edge_gradient_polarization_pointwise (G t) (grad w t)
    _ = _ := by
      rw [intervalIntegral.integral_sub (iG.add iD) (iM.const_mul 2),
        intervalIntegral.integral_add iG iD, intervalIntegral.integral_const_mul]

/-- C06a, the scalar/inner-product edge. Once the three signed identities
have been supplied, the original weak energy inequality yields the exact
relative balance consumed by native comparison. -/
theorem edge_relative_balance {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) {u : Velocity} {G : WeakGradient}
    (hu : LerayHopf ν (d.val 0) u G)
    (hk : KineticIdentity w) (hc : SignedCrossIdentity w u G)
    (hp : GradientPolarization w G) :
    RestartRelativeBalance ν w.path u G := by
  intro r hr
  have energy := hu.energy_initial r hr.1.le
  have kinetic := hk r hr
  have cross := hc r hr
  have pol := hp r hr
  change velocityEnergy (u r - vel w r) +
      2 * ν * (∫ t in (0 : ℝ)..r, gradientEnergy (fun j => G t j - grad w t j)) ≤
      -2 * ∫ t in (0 : ℝ)..r, restartTransportPairing w.path
        (fun s => u s - vel w s) t
  rw [pol]
  unfold velocityEnergy at energy kinetic cross ⊢
  rw [norm_sub_sq_real]
  nlinarith only [energy,kinetic,cross]

/-- C06b: reuse the existing exact signed-balance-to-comparison theorem.
This proof is independent of the still-open moving-test construction. -/
theorem edge_comparison_of_balance {ν : ℝ} (hν : 0 < ν)
    (balance : ∀ (d : PhysicalH1Sigma) (w : H1MildWindow hν d)
      (u : Velocity) (G : WeakGradient), LerayHopf ν (d.val 0) u G →
        RestartRelativeBalance ν w.path u G) :
    H1WindowWeakComparison hν := by
  intro d w u G hu
  exact hu.eq_restart_on_Icc_of_relative_balance hν w.duration_pos w.path
    (congrArg (fun z : PhysicalH1Sigma => z.val 0) w.initial)
    (balance d w u G hu)

/-- All still-open comparison construction edges are visible hypotheses.
No field is the final QFA statement or an assumed unconditional comparison. -/
structure ComparisonEdges (g : TestGraphCalibration) : Prop where
  moving : C01 g → C03 g
  work : C03 g → C04 g
  kinetic : C01 g → C03 g → C05Kinetic
  signed : C01 g → C05Signed
  polarization : C05Polarization

/-- Retain the old explicit-hypothesis record, but its polarization
field is now supplied by the independent C05p proof candidate. -/
theorem comparisonEdges_of_remaining (g : TestGraphCalibration)
    (moving : C01 g → C03 g) (work : C03 g → C04 g)
    (kinetic : C01 g → C03 g → C05Kinetic)
    (signed : C01 g → C05Signed) : ComparisonEdges g :=
  ⟨moving, work, kinetic, signed, edge_C05Polarization⟩

theorem edge_conditional_comparison (g : TestGraphCalibration)
    (density : C01 g) (edges : ComparisonEdges g) :
    ∀ ν (hν : 0 < ν), H1WindowWeakComparison hν := by
  have moving := edges.moving density
  have work := edges.work moving
  have kinetic := edges.kinetic density moving
  have signed := edges.signed density
  intro ν hν
  apply edge_comparison_of_balance hν
  intro d w u G hu
  obtain ⟨q,hq⟩ := edge_mild_rate w
  obtain ⟨m⟩ := moving ν hν d w q hq
  obtain ⟨intg,lim⟩ := work ν hν d w q hq u G hu m
  have cross := edge_cross_identity w q hu m lim
  exact edge_relative_balance w hu (kinetic ν hν d w)
    (signed ν hν d w q hq u G hu intg cross) (edges.polarization ν hν d w u G hu)

end
end AttackOnStokes.QFAEquivalence3.BottomUp
