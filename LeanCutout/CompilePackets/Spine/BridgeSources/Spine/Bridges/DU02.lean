import Spine.M09.RegularRetraction
import Spine.Bridges.DU01
import Spine.Bridges.M2_3

/-! # DU02 · GGH_CONSTRUCTIVE_IFF_NOT_OBSTRUCTIVE

Scope. Fix a horizon, its native open admitted set D with small-data core, and a total datum
retraction P:S→D fixing D. If phrasing coverage as exact witness readout, assume readout W→D is
onto.

Registered identity. D_T=S ⇔ F_acc=∅ ⇔ Injective(Γ_T:S→W/∼); with onto decoding this also gives
exact-datum coverage.

Proof status in the dossier. Derived on the registered inputs. The native total retraction,
quotient equivalence and exact decoder are hypotheses. An orthogonal retraction onto a closed
linear subspace would not establish a retraction onto nonlinear admission.

Dossier: endpoints/subspines/DU02.md
-/

namespace AttackOnStokes.Bridges.DU02

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A Q : Type*) where
  admitted : Set A
  accessible : Set A
  select : A → Q
  decode : Q → admitted

variable {A Q : Type*} (ctx : Context A Q)

/-- At a fixed context, D_T=S exactly when F_acc is empty. Inputs: IsOpen.preimage_of_continuous. -/
def step1 : Prop :=
  ctx.admitted = Set.univ ↔ ctx.accessible = ∅

/-- Ambient injectivity of Γ_T is equivalent to coverage. -/
def step2 : Prop :=
  Function.Injective ctx.select ↔ ctx.admitted = Set.univ

/-- Exact-datum readout detects the same coverage where the decoder is onto the admitted subtype. -/
def step3 : Prop :=
  Function.Surjective ctx.decode → ((∀ a, ∃ q, (ctx.decode q).val = a) ↔ ctx.admitted = Set.univ)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

open Set in
/-- Points represented by finite component endpoints on a nonzero exponential ray. -/
def accessibleEnds {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    (D : Set E) : Set E :=
  {v | ∃ a : E, a ≠ 0 ∧ ∃ t b : ℝ, Real.exp t • a ∈ D ∧
    b ∈ frontier (connectedComponentIn {s : ℝ | Real.exp s • a ∈ D} t) ∧ v = Real.exp b • a}

open Set in
/-- A missing datum in an open domain containing zero has an accessible radial endpoint. -/
theorem coverage_iff_empty {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    (D : Set E) (ho : IsOpen D) (hz : 0 ∈ D) : D = univ ↔ accessibleEnds D = ∅ := by
  constructor
  · intro h
    rw [h]
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro v ⟨a, _, t, b, _, hb, _⟩
    simp [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] at hb
  · intro empty
    apply Set.eq_univ_of_forall
    intro a
    by_contra ha
    have hn : a ≠ 0 := fun h => ha (h ▸ hz)
    obtain ⟨r, hr, _, hmiss, hend⟩ := DU01.firstMissingOnRay D ho hz a hn ha
    let b := Real.log r
    let t := b - 1
    have ht : t < b := by dsimp [t]; linarith
    have comp := hend t ht
    have htmem : Real.exp t • a ∈ D := by
      have h : t ∈ connectedComponentIn {s : ℝ | Real.exp s • a ∈ D} t := by rw [comp]; exact ht
      exact connectedComponentIn_subset {s : ℝ | Real.exp s • a ∈ D} t h
    have hb : b ∈ frontier (connectedComponentIn {s : ℝ | Real.exp s • a ∈ D} t) := by
      rw [comp, frontier_Iio]
      exact mem_singleton _
    have mem : Real.exp b • a ∈ accessibleEnds D := ⟨a, hn, t, b, htmem, hb, rfl⟩
    rw [empty] at mem
    exact mem

open Set in
/-- Use the same admitted set for radial access, the quotient readout,
and its total retraction. The result characterizes coverage at a fixed horizon. -/
theorem ofOpenDomainRetraction {E Q : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    (D : Set E) (ho : IsOpen D) (hz : 0 ∈ D) (e : Q ≃ D)
    (P : GGHRegularRetraction E (· ∈ D)) :
    conclusion (⟨D, accessibleEnds D, fun a => e.symm (P.project a), e⟩ : Context E Q) := by
  refine ⟨coverage_iff_empty D ho hz, ?_⟩
  constructor
  · change Function.Injective (fun a => e.symm (P.project a)) ↔ D = univ
    rw [Set.eq_univ_iff_forall]
    exact ⟨fun h => (GGH_INJECTIVITY_IFF_CLOSURE P).mp
      (fun x y hxy => h (congrArg e.symm hxy)),
      fun h x y hxy => (GGH_INJECTIVITY_IFF_CLOSURE P).mpr h (e.symm.injective hxy)⟩
  · intro onto
    change (∀ a, ∃ q, (e q).val = a) ↔ D = univ
    rw [Set.eq_univ_iff_forall]
    constructor
    · intro h a
      obtain ⟨q, rfl⟩ := h a
      exact (e q).property
    · intro h a
      exact ⟨e.symm ⟨a, h a⟩, congrArg Subtype.val (e.apply_symm_apply ⟨a, h a⟩)⟩

end

end AttackOnStokes.Bridges.DU02
