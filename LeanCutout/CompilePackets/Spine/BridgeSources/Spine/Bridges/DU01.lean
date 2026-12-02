import Mathlib.Topology.Order.IntermediateValue
import Spine.Bridges.M4_3
import Spine.Bridges.M6_4

/-! # DU01 · GGH_MISSING_DATUM_FIRST_OBSTRUCTION

Scope. Let D be open at fixed horizon and let A≠0 be smooth with A∉D. Assume native small-data
admission on an initial segment tA, 0≤t<δ. In calibrated quadratic coordinates the zero
reference gives such a segment from 4‖Q‖ t‖EA‖<1.

Registered identity. A∉D_T, A≠0 ⇒ ∃λ_*∈(0,1], [0,λ_*)A⊂D_T and λ_*A∉D_T.

Proof status in the dossier. Derived on the registered inputs. This locates the first missing
point from a specified nonadmitted datum at fixed horizon. Neither the scalar pullback nor the
contraction constructs such a datum.

Dossier: endpoints/subspines/DU01.md
-/

namespace AttackOnStokes.Bridges.DU01

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A : Type*) where
  admitted : Set A
  scale : ℝ → A → A
  zeroDatum : A
  logRightEndpoint : A → ℝ → Prop

variable {A : Type*} (ctx : Context A)

/-- A specified missing nonzero datum A forces a first obstruction on the segment from 0 to A.
Inputs: IsClosed.preimage_of_continuous, exists_fixedPoint_of_controlled. -/
def step1 : Prop :=
  ∀ a, a ≠ ctx.zeroDatum → a ∉ ctx.admitted → ∃ r ∈ Set.Ioc (0 : ℝ) 1, (∀ s ∈ Set.Ico (0 : ℝ) r,
    ctx.scale s a ∈ ctx.admitted) ∧ ctx.scale r a ∉ ctx.admitted

/-- This point is the finite right endpoint of the initial admitted log-amplitude component. Inputs:
S1. -/
def step2 : Prop :=
  ∀ a r, 0 < r → (∀ s ∈ Set.Ico (0 : ℝ) r, ctx.scale s a ∈ ctx.admitted) → ctx.scale r a ∉
    ctx.admitted → ctx.logRightEndpoint a (Real.log r)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  ∀ a, a ≠ ctx.zeroDatum → a ∉ ctx.admitted → ∃ r ∈ Set.Ioc (0 : ℝ) 1, (∀ s ∈ Set.Ico (0 : ℝ) r,
    ctx.scale s a ∈ ctx.admitted) ∧ ctx.scale r a ∉ ctx.admitted ∧ ctx.logRightEndpoint a (Real.log
    r)

theorem ofFirstMissing (firstPoint : step1 ctx) (endpoint : step2 ctx) : conclusion ctx := by
  intro a hn ha
  obtain ⟨r, hr, before, missing⟩ := firstPoint a hn ha
  exact ⟨r, hr, before, missing, endpoint a r hr.1 before missing⟩

open Set in
/-- The excluded log-amplitude bounds the whole initial connected component.
Log-amplitudes here are relative to the given datum as direction. -/
theorem firstMissingOnRay {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    (D : Set E) (ho : IsOpen D) (hz : 0 ∈ D) :
    let ctx : Context E := ⟨D, (· • ·), 0, fun a b =>
      ∀ t < b, connectedComponentIn {s : ℝ | Real.exp s • a ∈ D} t = Iio b⟩
    conclusion ctx := by
  dsimp only
  intro a _ missing
  let K := Icc (0 : ℝ) 1 ∩ (fun r : ℝ => r • a) ⁻¹' Dᶜ
  have hc : IsClosed K := isClosed_Icc.inter (ho.isClosed_compl.preimage (continuous_id.smul continuous_const))
  have one : (1 : ℝ) ∈ K := ⟨⟨zero_le_one, le_rfl⟩, by simpa using missing⟩
  have minK : IsLeast K (sInf K) :=
    ⟨hc.csInf_mem ⟨1, one⟩ ⟨0, fun x hx => hx.1.1⟩, fun x hx => csInf_le ⟨0, fun x hx => hx.1.1⟩ hx⟩
  let r := sInf K
  have hr : 0 < r := lt_of_le_of_ne minK.1.1.1 (by
    intro he
    have out := minK.1.2
    change r • a ∉ D at out
    rw [← he, zero_smul] at out
    exact out hz)
  have before : ∀ s ∈ Ico (0 : ℝ) r, s • a ∈ D := by
    intro s hs
    by_contra he
    exact (not_le_of_gt hs.2) (minK.2 ⟨⟨hs.1, hs.2.le.trans minK.1.1.2⟩, he⟩)
  refine ⟨r, ⟨hr, minK.1.1.2⟩, before, minK.1.2, ?_⟩
  intro t ht
  let ray := {s : ℝ | Real.exp s • a ∈ D}
  have inside : Iio (Real.log r) ⊆ ray := by
    intro s hs
    exact before _ ⟨(Real.exp_pos _).le, (Real.lt_log_iff_exp_lt hr).mp hs⟩
  have out : Real.log r ∉ ray := by
    change Real.exp (Real.log r) • a ∉ D
    rw [Real.exp_log hr]
    exact minK.1.2
  apply Set.Subset.antisymm _ (isPreconnected_Iio.subset_connectedComponentIn ht inside)
  intro x hx
  by_contra h
  have hle : Real.log r ≤ x := le_of_not_gt h
  have mid := isPreconnected_connectedComponentIn.Icc_subset (mem_connectedComponentIn (inside ht)) hx
  exact out (connectedComponentIn_subset ray t (mid ⟨ht.le, hle⟩))

end

end AttackOnStokes.Bridges.DU01
