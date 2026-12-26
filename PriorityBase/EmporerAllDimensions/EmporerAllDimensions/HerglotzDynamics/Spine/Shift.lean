import EmporerAllDimensions.HerglotzDynamics.Spine.Cube
import Mathlib.Data.Nat.Pairing

/-! A single continuous map on a compact family of analytic profiles.
The pairing puts time in the first slot and the sensor in the second.
The state space enters only in the choice of invariant subspace. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics

open Topology

def advance (a : Cube) : Cube :=
  fun k => a (Nat.pair ((Nat.unpair k).1 + 1) (Nat.unpair k).2)

def rowZero (a : Cube) : Cube := fun i => a (Nat.pair 0 i)

theorem advance_continuous : Continuous advance :=
  continuous_pi fun k => continuous_apply (Nat.pair ((Nat.unpair k).1 + 1) (Nat.unpair k).2)

theorem rowZero_continuous : Continuous rowZero :=
  continuous_pi fun i => continuous_apply (Nat.pair 0 i)

variable {X : Type*}

def record (b : X → Cube) (T : X → X) (x : X) : Cube :=
  fun k => b (T^[(Nat.unpair k).1] x) (Nat.unpair k).2

theorem rowZero_record (b : X → Cube) (T : X → X) :
    rowZero ∘ record b T = b := by
  funext x i
  simp [Function.comp, rowZero, record]

theorem advance_record (b : X → Cube) (T : X → X) (x : X) :
    advance (record b T x) = record b T (T x) := by
  funext k
  simp only [advance, record, Nat.unpair_pair, Function.iterate_succ_apply]

variable [TopologicalSpace X]

theorem record_embedding {b : X → Cube} (hb : IsEmbedding b)
    {T : X → X} (hT : Continuous T) : IsEmbedding (record b T) := by
  refine IsEmbedding.of_comp ?_ rowZero_continuous ?_
  · apply continuous_pi
    intro k
    exact (continuous_apply (Nat.unpair k).2).comp
      (hb.continuous.comp (hT.iterate (Nat.unpair k).1))
  · rw [rowZero_record]
    exact hb

abbrev Model := Set.range cubeMap

def chart : Cube ≃ₜ Model := cubeMap_closed.isEmbedding.toHomeomorph

def shift (A : Model) : Model := chart (advance (chart.symm A))

theorem shift_continuous : Continuous shift :=
  chart.continuous.comp (advance_continuous.comp chart.symm.continuous)

theorem model_strict (A : Model) : IsProfile A.val := by
  obtain ⟨a, ha⟩ := A.property
  rw [← ha]
  exact cubeMap_strict a

theorem shift_chart (a : Cube) : shift (chart a) = chart (advance a) := by
  rw [shift, chart.symm_apply_apply]

theorem shift_universal [T3Space X] [TopologicalSpace.SecondCountableTopology X]
    (T : X → X) (hT : Continuous T) :
    ∃ e : X → Model, IsEmbedding e ∧
      ∀ (n : ℕ) (x : X), shift^[n] (e x) = e (T^[n] x) := by
  obtain ⟨b, hb⟩ := cube_embedding X
  let e := chart ∘ record b T
  have he (x : X) : shift (e x) = e (T x) :=
    (shift_chart (record b T x)).trans (congrArg chart (advance_record b T x))
  refine ⟨e, chart.isEmbedding.comp (record_embedding hb hT), ?_⟩
  intro n x
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, he]

end EmporerAllDimensions.HerglotzDynamics
end
