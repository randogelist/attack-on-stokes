import Mathlib.Algebra.Lie.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Spine.M01.CriticalStokes
import Spine.Bridges.M5_1
import Spine.Bridges.M5_2

/-! # M5.3 · GGH_TRANSPORTED_TANGENT_LIE_METRIC

Scope. M5.1 gives the continuous smooth-core bracket. M5.2 gives Jₐ:S→gₐ with inverse trace and
a bounded critical extension, in the calibrated graph inner product.

Registered identity. [J_a h,J_a k]_a=J_a[h,k],   g_a(h,k)=⟨J_a h,J_a k⟩_X,   g_a(h,h)=‖h‖²+‖C_a
h‖².

Proof status in the dossier. Derived on the registered inputs. The smooth Lie representation and
inner-product pullback use M5.1–M5.2 and the registered scaled Stokes isometry. The tangent
bracket is defined on smooth vectors; the equivalent completed norm is a critical Hilbert-space
statement.

Dossier: endpoints/subspines/M5.3.md
-/

namespace AttackOnStokes.Bridges.M5_3

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A X : Type*) where
  admitted : Set A
  tangent : A → A → X
  correction : A → A → X
  bracket : A → A → A
  transported : A → X → X → X
  metric : A → A → A → ℝ
  criticalNorm : A → ℝ

variable {A X : Type*} [TopologicalSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X] (ctx : Context A X)

/-- Transport through J_a gives a Lie bracket on the smooth tangent fibre. Inputs:
advectionField_field. -/
def step1 : Prop :=
  ∀ a ∈ ctx.admitted, ∀ h k, ctx.transported a (ctx.tangent a h) (ctx.tangent a k) = ctx.tangent a
    (ctx.bracket h k)

/-- The graph inner product gives a positive-definite weak Hilbert metric. Inputs: familyNorm_sq. -/
def step2 : Prop :=
  ∀ a ∈ ctx.admitted, ∀ h k, ctx.metric a h k = ⟪ctx.tangent a h, ctx.tangent a k⟫_ℝ ∧ ctx.metric a
    h h = ctx.criticalNorm h ^ 2 + ‖ctx.correction a h‖ ^ 2

/-- The metric varies continuously on the chart. Inputs: S2. -/
def step3 : Prop :=
  ∀ h k, ContinuousOn (fun a => ctx.metric a h k) ctx.admitted

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx


section SmoothTransport

variable {S H X Y : Type*} [TopologicalSpace S] [LieRing S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Pull the native graph inner product back along the smooth-core inclusion and
the bounded critical lift. Off its smooth image the bracket has no analytic claims. -/
noncomputable def smoothContext (D : CriticalStokesData H X Y) (U : Set S)
    (i : S → H) (J : S → H →L[ℝ] X) : Context S X where
  admitted := U
  tangent a h := J a (i h)
  correction a h := J a (i h) - D.heat (i h)
  bracket h k := ⁅h,k⁆
  transported a x y := J a (i ⁅Function.invFun i (D.trace x), Function.invFun i (D.trace y)⁆)
  metric a h k := ⟪J a (i h), J a (i k)⟫_ℝ
  criticalNorm h := ‖i h‖

/-- Smooth trace and bounded tangent response suffice for the published transport
identity. The topology of the bracket is that of the smooth fibre. -/
theorem ofSmoothTangent (D : CriticalStokesData H X Y) (U : Set S)
    (i : S → H) (hi : Function.Injective i) (J : S → H →L[ℝ] X)
    (tr : ∀ a ∈ U, ∀ h : H, D.trace (J a h) = h)
    (hJ : ContinuousOn J U) :
    conclusion (smoothContext D U i J) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha h k
    simp [smoothContext, tr a ha, Function.leftInverse_invFun hi _]
  · intro a ha h k
    refine ⟨rfl, ?_⟩
    change ⟪J a (i h), J a (i h)⟫_ℝ = _
    rw [real_inner_self_eq_norm_sq]
    simpa [smoothContext, tr a ha] using criticalHeat_normSq_split D (J a (i h))
  · intro h k
    change ContinuousOn (fun a => ⟪J a (i h), J a (i k)⟫_ℝ) U
    exact (hJ.clm_apply continuousOn_const).inner (hJ.clm_apply continuousOn_const)

/-- The two-sided estimate on the critical completion gives a genuine positive metric. -/
theorem criticalMetricBounds (D : CriticalStokesData H X Y) (L : H →L[ℝ] X)
    (tr : ∀ h, D.trace (L h) = h) (h : H) :
    ‖h‖ ^ 2 ≤ ⟪L h, L h⟫_ℝ ∧ ⟪L h, L h⟫_ℝ ≤ ‖L‖ ^ 2 * ‖h‖ ^ 2 := by
  rw [real_inner_self_eq_norm_sq]
  constructor
  · have split := criticalHeat_normSq_split D (L h)
    rw [tr] at split
    nlinarith [sq_nonneg (‖L h - D.heat h‖)]
  · simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm h) 2

/-- The transported adjoint commutator identity and smooth-topology continuity
are preserved by the smooth tangent chart and its inverse. -/
theorem smoothAdjointTransport {G : Type*} [TopologicalSpace G] (e : S ≃ₜ G)
    (hbr : Continuous (fun p : S × S => ⁅p.1,p.2⁆)) :
    let b := fun x y : G => e ⁅e.symm x, e.symm y⁆
    Continuous (fun p : G × G => b p.1 p.2) ∧
    ∀ x y z : G, e.symm (b x (b y z)) - e.symm (b y (b x z)) = e.symm (b (b x y) z) := by
  constructor
  · exact e.continuous.comp (hbr.comp ((e.symm.continuous.comp continuous_fst).prodMk
      (e.symm.continuous.comp continuous_snd)))
  · intro x y z
    simp only [Homeomorph.symm_apply_apply]
    have h := leibniz_lie (e.symm x) (e.symm y) (e.symm z)
    rw [h, add_sub_cancel_right]


omit [LieRing S] [CompleteSpace H] in
/-- For the calibrated response `J = L⁻¹ E`, operator-norm continuity of the
tangent lift follows on the invertible set. -/
theorem continuousOnTangentResponse (U : Set S) (L : S → X →L[ℝ] X)
    (hL : ContinuousOn L U) (hinv : ∀ a ∈ U, (L a).IsInvertible) (E : H →L[ℝ] X) :
    ContinuousOn (fun a => (ContinuousLinearMap.inverse (L a)).comp E) U := by
  apply ContinuousOn.clm_comp _ continuousOn_const
  intro a ha
  exact ((hinv a ha).contDiffAt_map_inverse (n := 0)).continuousAt.comp_continuousWithinAt (hL a ha)

/-- The identities on the actual smooth image of the tangent lift, with its smooth
parameters, and the two critical norm bounds for the same metric. -/
theorem calibratedConclusion [Module ℝ S] (D : CriticalStokesData H X Y) (U : Set S)
    (i : S →L[ℝ] H) (hi : Function.Injective i) (J : S → H →L[ℝ] X)
    (tr : ∀ a ∈ U, ∀ h : H, D.trace (J a h) = h) (hJ : ContinuousOn J U)
    (hbr : Continuous (fun p : S × S => ⁅p.1,p.2⁆)) :
    let c := smoothContext D U i J
    conclusion c ∧
    (∀ a ∈ U, Continuous (fun p : S × S => c.transported a (c.tangent a p.1) (c.tangent a p.2))) ∧
    (∀ a ∈ U, ∀ h k l : S,
      c.transported a (c.tangent a h) (c.transported a (c.tangent a k) (c.tangent a l)) -
      c.transported a (c.tangent a k) (c.transported a (c.tangent a h) (c.tangent a l)) =
      c.transported a (c.transported a (c.tangent a h) (c.tangent a k)) (c.tangent a l)) ∧
    (∀ a ∈ U, ∀ h, ‖i h‖ ^ 2 ≤ c.metric a h h ∧ c.metric a h h ≤ ‖J a‖ ^ 2 * ‖i h‖ ^ 2) ∧
    ContinuousOn (fun p : S × (S × S) => c.metric p.1 p.2.1 p.2.2) (U ×ˢ Set.univ) := by
  let c := smoothContext D U i J
  have hc := ofSmoothTangent D U i hi J tr hJ
  refine ⟨hc, ?_, ?_, fun a ha h => criticalMetricBounds D (J a) (tr a ha) (i h), ?_⟩
  · intro a ha
    have eq (p : S × S) := hc.1 a ha p.1 p.2
    simp only [eq]
    exact ((J a).continuous.comp (i.continuous.comp hbr))
  · intro a ha h k l
    change c.transported a _ (c.transported a _ _) - c.transported a _ (c.transported a _ _) =
      c.transported a (c.transported a _ _) _
    have ht (h k : S) : c.transported a (c.tangent a h) (c.tangent a k) = c.tangent a ⁅h,k⁆ :=
      hc.1 a ha h k
    rw [ht k l, ht h l, ht h k, ht h ⁅k,l⁆, ht k ⁅h,l⁆, ht ⁅h,k⁆ l]
    change J a (i _) - J a (i _) = J a (i _)
    rw [← map_sub, ← map_sub, leibniz_lie, add_sub_cancel_right]
  · have j : ContinuousOn (fun p : S × (S × S) => J p.1) (U ×ˢ Set.univ) :=
      hJ.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    exact (j.clm_apply (i.continuous.comp (continuous_fst.comp continuous_snd)).continuousOn).inner
      (j.clm_apply (i.continuous.comp (continuous_snd.comp continuous_snd)).continuousOn)

end SmoothTransport

end

end AttackOnStokes.Bridges.M5_3
