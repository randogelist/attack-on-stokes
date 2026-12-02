import Spine.Bridges.PhysicalGraph
import Spine.Bridges.M4_2
import Spine.Bridges.M4_3
import Spine.Bridges.M4_5

/-! # M3.1 · GGH_EXACT_GRAPH_REGULARITY

Scope. M4.1 identifies Stokes coordinates S_Tu=(tr u,u_t+νAu). M4.2 gives the native signed
Duhamel product and invertible L_z on the graph. Use actual translation-equivariant operators
and native interval restriction. D≥2, s=d/2−1.

Registered identity. F_T(u)=E_Ta ⇒ tr(u)=a,   ∂ₜu+νAu+P div(u⊗u)=0;   F_T(u)=F_T(v) ⇒ u=v in
X_T.

Proof status in the dossier. Derived on the registered inputs. Requires an actual hit, the
native two-sided critical response and the stated trace, restart, product and translation
properties. The local periodic and smooth-order results support their specified regularity
classes. Existence for arbitrary data is a separate premise.

Dossier: endpoints/subspines/M3.1.md
-/

namespace AttackOnStokes.Bridges.M3_1

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A X : Type*) where
  graph : X → X
  heat : A → X
  trace : X → A
  projectedNSE : X → Prop
  smoothClosed : X → Prop
  smoothPositive : X → Prop
  smoothData : A → Prop

variable {A X : Type*} (ctx : Context A X)

/-- An exact graph hit has trace a and solves the projected NSE. Inputs:
inhomogeneous_heat_value_hasDerivAt, LocalSobolevFlow.physical_equation,
LocalSobolevFlow.initial_eq. -/
def step1 : Prop :=
  ∀ u a, ctx.graph u = ctx.heat a → ctx.trace u = a ∧ ctx.projectedNSE u

/-- The same-datum graph hit is unique. Inputs: initial_classical_front_unique. -/
def step2 : Prop :=
  Function.Injective ctx.graph

/-- Smooth spatial data give all required spatial and temporal derivatives. Inputs: S1,
LocalSobolevFlow.velocity_spacetime_smooth, smoothField_realization. -/
def step3 : Prop :=
  ∀ u a, ctx.graph u = ctx.heat a → ctx.smoothData a → ctx.smoothClosed u

/-- Rough graph data smooth at positive times for the same trajectory. Inputs: S3,
CRITICAL_POSITIVE_SCALE_TIME_SMOOTH. -/
def step4 : Prop :=
  ∀ u a, ctx.graph u = ctx.heat a → ctx.smoothPositive u

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  (∀ u a, ctx.graph u = ctx.heat a → ctx.trace u = a ∧ ctx.projectedNSE u ∧ ctx.smoothPositive u ∧
    (ctx.smoothData a → ctx.smoothClosed u)) ∧ Function.Injective ctx.graph

end

end AttackOnStokes.Bridges.M3_1

namespace AttackOnStokes.Bridges.M3_1

open PhysicalGraph FourierPressure MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

variable {d : ℕ} {A F X K : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup K] [NormedSpace ℂ K] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

/-- A restarted window uses its own native Stokes space, inverse and
Fourier coordinates. Its velocity is the restriction of the original
physical representative on this interval. -/
structure Window (S : X ≃L[ℝ] A × F) (B : X →L[ℝ] X →L[ℝ] F) (k : Fin d → Ω → ℂ)
    (C : X →L[ℝ] Lp K 2 μ) (E : ℕ → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (s T : ℝ) (u₀ : ℝ → Vec d → Vec d) where
  u : X
  a : A
  hit : u-M4_2.signedDuhamel S B u u = PhysicalGraph.heat S a
  inverse : X ≃L[ℝ] X
  differential : ∀ v, inverse v = M4_2.differential (M4_2.signedDuhamel S B) u v
  tr : Translation k C S B
  velocity : X → ℝ → Vec d → Vec d
  same : ∀ t ∈ Icc s T, velocity u t = u₀ t
  scale : Scale E (Vec d) (Vec d) S B s T k C velocity

/-- Prove positive-time smoothness on the same trajectory. The actual
smoothing coordinate in L²(time × frequency) supplies a higher-order
slice by Fubini, and only finitely many restarts precede each desired
order. Different windows may have different trajectory and forcing types. -/
theorem smoothingOnRestarts
    {Xs As Fs : ℝ → Type*} [∀ s, NormedAddCommGroup (Xs s)] [∀ s, NormedSpace ℝ (Xs s)]
    [∀ s, CompleteSpace (Xs s)] [∀ s, NormedAddCommGroup (As s)] [∀ s, NormedSpace ℝ (As s)]
    [∀ s, NormedAddCommGroup (Fs s)] [∀ s, NormedSpace ℝ (Fs s)]
    {Es : ℝ → ℕ → Type*} [∀ s i, NormedAddCommGroup (Es s i)] [∀ s i, NormedSpace ℝ (Es s i)]
    [∀ s i, CompleteSpace (Es s i)]
    (T : ℝ) (v : ℝ → Vec d → Vec d) (S : ∀ s, Xs s ≃L[ℝ] As s × Fs s)
    (B : ∀ s, Xs s →L[ℝ] Xs s →L[ℝ] Fs s)
    (measure : ℝ → Measure Ω) (k : ℝ → Fin d → Ω → ℂ)
    (C : ∀ s, Xs s →L[ℝ] Lp K 2 (measure s))
    (W : ∀ s ∈ Ico 0 T, Window (S s) (B s) (k s) (C s) (Es s) s T v)
    {Ξ : Type*} [MeasurableSpace Ξ] (freq : Measure Ξ) [SFinite freq]
    (weight : Ξ → ℝ) (smoothingModes : ℝ → Ξ → K)
    (smoothingCoordinate : ∀ s (hs : s ∈ Ico 0 T) j, spatialOrder (k s) (C s) (W s hs).u j →
      MemLp (fun z : ℝ × Ξ => weight z.2 ^ j • smoothingModes z.1 z.2) 2 ((volume.restrict (Ioc s T)).prod freq))
    (dataCalibration : ∀ s (hs : s ∈ Ico 0 T) j, MemLp (fun ξ => weight ξ ^ j • smoothingModes s ξ) 2 freq →
      (W s hs).tr.dataOrder (W s hs).a (j+1))
    (restrictOrder : ∀ r (hr : r ∈ Ico 0 T) s (hs : s ∈ Ico 0 T), r ≤ s → ∀ j,
      spatialOrder (k r) (C r) (W r hr).u j → spatialOrder (k s) (C s) (W s hs).u j) :
    ∀ δ ∈ Ioo 0 T, ContDiffOn ℝ ∞ (fun z : ℝ × Vec d => v z.1 z.2) (Icc δ T ×ˢ univ) := by
  have high (j : ℕ) : ∀ s (hs : s ∈ Ioo 0 T), spatialOrder (k s) (C s) (W s ⟨hs.1.le,hs.2⟩).u j := by
    induction j with
    | zero =>
      intro s hs
      simpa [spatialOrder] using Lp.memLp (C s (W s ⟨hs.1.le,hs.2⟩).u)
    | succ j ih =>
      intro s hs
      obtain ⟨r,hr,hrs⟩ := exists_between hs.1
      have hr' : r ∈ Ioo 0 T := ⟨hr,hrs.trans hs.2⟩
      obtain ⟨τ,hτ,good⟩ := GraphReadout.goodSlice (s := r) le_rfl hrs hs.2.le
        (smoothingCoordinate r ⟨hr.le,hr'.2⟩ j (ih r hr'))
      have hτ' : τ ∈ Ico 0 T := ⟨(hr.trans hτ.1).le,hτ.2.trans hs.2⟩
      let w := W τ hτ'
      exact restrictOrder τ hτ' s ⟨hs.1.le,hs.2⟩ hτ.2.le _ (w.tr.gain w.hit w.inverse w.differential _
        (dataCalibration τ hτ' j good))
  intro δ hδ
  let w := W δ ⟨hδ.1.le,hδ.2⟩
  apply (w.scale.smoothOfOrders hδ.2 w.hit (fun j => high j δ hδ)).congr
  intro z hz
  exact congrFun (w.same z.1 hz.1).symm z.2

/-- Native interval restriction together with its registered L² smoothing
coordinate and Sobolev characterization of data translations. -/
structure RestartCalibration
    {Xs As Fs : ℝ → Type*} [∀ s, NormedAddCommGroup (Xs s)] [∀ s, NormedSpace ℝ (Xs s)]
    [∀ s, CompleteSpace (Xs s)] [∀ s, NormedAddCommGroup (As s)] [∀ s, NormedSpace ℝ (As s)]
    [∀ s, NormedAddCommGroup (Fs s)] [∀ s, NormedSpace ℝ (Fs s)]
    {Es : ℝ → ℕ → Type*} [∀ s i, NormedAddCommGroup (Es s i)] [∀ s i, NormedSpace ℝ (Es s i)]
    [∀ s i, CompleteSpace (Es s i)]
    (T : ℝ) (v : ℝ → Vec d → Vec d) (S : ∀ s, Xs s ≃L[ℝ] As s × Fs s)
    (B : ∀ s, Xs s →L[ℝ] Xs s →L[ℝ] Fs s)
    (measure : ℝ → Measure Ω) (k : ℝ → Fin d → Ω → ℂ)
    (C : ∀ s, Xs s →L[ℝ] Lp K 2 (measure s))
    {Ξ : Type*} [MeasurableSpace Ξ] (freq : Measure Ξ) where
  W : ∀ s ∈ Ico 0 T, Window (S s) (B s) (k s) (C s) (Es s) s T v
  weight : Ξ → ℝ
  modes : ℝ → Ξ → K
  smoothingCoordinate : ∀ s (hs : s ∈ Ico 0 T) j, spatialOrder (k s) (C s) (W s hs).u j →
    MemLp (fun z : ℝ × Ξ => weight z.2 ^ j • modes z.1 z.2) 2 ((volume.restrict (Ioc s T)).prod freq)
  dataCalibration : ∀ s (hs : s ∈ Ico 0 T) j, MemLp (fun ξ => weight ξ ^ j • modes s ξ) 2 freq →
    (W s hs).tr.dataOrder (W s hs).a (j+1)
  restrictOrder : ∀ r (hr : r ∈ Ico 0 T) s (hs : s ∈ Ico 0 T), r ≤ s → ∀ j,
    spatialOrder (k r) (C r) (W r hr).u j → spatialOrder (k s) (C s) (W s hs).u j


def physicalContext {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    (T : ℝ) (S : X ≃L[ℝ] A × F) (B : X →L[ℝ] X →L[ℝ] F)
    {k : Fin d → Ω → ℂ} {C : X →L[ℝ] Lp K 2 μ} (translations : Translation k C S B)
    (velocity : X → ℝ → Vec d → Vec d) (pressure : PressureReadout d μ' S B velocity) : Context A X where
  graph u := u-M4_2.signedDuhamel S B u u
  heat := PhysicalGraph.heat S
  trace u := (S u).1
  projectedNSE u := (S u).2 + B u u = 0 ∧ pressure.equation u
  smoothClosed u := ContDiffOn ℝ ∞ (fun z : ℝ × Vec d => velocity u z.1 z.2) (Icc 0 T ×ˢ univ)
  smoothPositive u := ∀ δ ∈ Ioo 0 T, ContDiffOn ℝ ∞ (fun z : ℝ × Vec d => velocity u z.1 z.2) (Icc δ T ×ˢ univ)
  smoothData a := ∀ j, translations.dataOrder a j

/-- At each exact native graph hit, recover the original initial data,
the ordinary Fourier pressure equation and smoothness of the same
physical trajectory. Only the registered restrictions of this hit enter. -/
theorem nativeGraphRegularity {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    (T : ℝ) (hT : 0 < T) (S : X ≃L[ℝ] A × F) (B : X →L[ℝ] X →L[ℝ] F)
    {k : Fin d → Ω → ℂ} {C : X →L[ℝ] Lp K 2 μ} (translations : Translation k C S B)
    (velocity : X → ℝ → Vec d → Vec d) (pressure : PressureReadout d μ' S B velocity)
    (cal : Scale E (Vec d) (Vec d) S B 0 T k C velocity)
    (L : X → X ≃L[ℝ] X) (linear : ∀ u v, L u v = M4_2.differential (M4_2.signedDuhamel S B) u v)
    {Xs As Fs : ℝ → Type*} [∀ s, NormedAddCommGroup (Xs s)] [∀ s, NormedSpace ℝ (Xs s)]
    [∀ s, CompleteSpace (Xs s)] [∀ s, NormedAddCommGroup (As s)] [∀ s, NormedSpace ℝ (As s)]
    [∀ s, NormedAddCommGroup (Fs s)] [∀ s, NormedSpace ℝ (Fs s)]
    {Es : ℝ → ℕ → Type*} [∀ s i, NormedAddCommGroup (Es s i)] [∀ s i, NormedSpace ℝ (Es s i)]
    [∀ s i, CompleteSpace (Es s i)]
    (Sw : ∀ s, Xs s ≃L[ℝ] As s × Fs s)
    (Bw : ∀ s, Xs s →L[ℝ] Xs s →L[ℝ] Fs s)
    (measure : ℝ → Measure Ω) (kw : ℝ → Fin d → Ω → ℂ)
    (Cw : ∀ s, Xs s →L[ℝ] Lp K 2 (measure s))
    {Ξ : Type*} [MeasurableSpace Ξ] (freq : Measure Ξ) [SFinite freq]
    (restarts : ∀ u a, u-M4_2.signedDuhamel S B u u = PhysicalGraph.heat S a →
      Nonempty (RestartCalibration (Es := Es) T (velocity u) Sw Bw measure kw Cw freq)) :
    conclusion (physicalContext T S B translations velocity pressure) := by
  constructor
  · intro u a hit
    obtain ⟨tr,res⟩ := PhysicalGraph.exactHit S B hit
    obtain ⟨r⟩ := restarts u a hit
    refine ⟨tr,⟨res,pressure.atHit hit⟩,?_,?_⟩
    · exact smoothingOnRestarts T (velocity u) Sw Bw measure kw Cw r.W freq r.weight r.modes
        r.smoothingCoordinate r.dataCalibration r.restrictOrder
    · intro hs
      exact cal.smoothOfOrders hT hit (fun j => translations.gain hit (L u) (linear u) j (hs j))
  · apply PhysicalGraph.graphInjective
    intro u v w h
    exact (L u).injective ((linear u v).trans (h.trans (linear u w).symm))

end
end AttackOnStokes.Bridges.M3_1

#print axioms AttackOnStokes.Bridges.M3_1.smoothingOnRestarts
#print axioms AttackOnStokes.Bridges.M3_1.nativeGraphRegularity
