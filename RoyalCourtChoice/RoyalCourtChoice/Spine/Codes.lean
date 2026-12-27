import RoyalCourtChoice.Spine.Core

/-!
Digit formulation. The cube on I × Nat is the array of all digits of a point
of K^I. At every array entry the triple must contain both binary values.
Zero is the index of the first digit. This file depends only on Core and Init.
-/

namespace RoyalCourtChoice
set_option autoImplicit false
universe u v

def DigitFamily {L : Type u} (I : L → Type v) : Prop :=
  CubeFamily (fun l => I l × Nat)

def DigitCourt : Prop :=
  ∀ (L : Type u) (I : L → Type v), (∀ l, Nonempty (I l)) → DigitFamily I

/-- Lift the unique selected index to the first digit in its row. -/
theorem digits_of_graph {L : Type u} {I : L → Type v} (h : HasGraph I) : DigitFamily I := by
  obtain ⟨G, hG⟩ := h
  unfold DigitFamily
  apply cube_of_graph
  refine ⟨fun l p => G l p.1 ∧ p.2 = 0, ?_⟩
  intro l
  obtain ⟨i, hi, hu⟩ := hG l
  refine ⟨(i, 0), ⟨hi, rfl⟩, ?_⟩
  intro p hp
  exact Prod.ext (hu p.1 hp.1) hp.2

/-- Project the unique winning digit without selecting any auxiliary data. -/
theorem graph_of_digits (em : LogicEM) {L : Type u} {I : L → Type v}
    (h : DigitFamily I) : HasGraph I := by
  have hh : HasGraph (fun l => I l × Nat) := graph_of_cube em h
  obtain ⟨G, hG⟩ := hh
  refine ⟨fun l i => ∃ n : Nat, G l (i, n), ?_⟩
  intro l
  obtain ⟨⟨i, n⟩, hi, hu⟩ := hG l
  refine ⟨i, ⟨n, hi⟩, ?_⟩
  rintro j ⟨m, hm⟩
  exact congrArg Prod.fst (hu (j, m) hm)

theorem digits_iff_graph (em : LogicEM) {L : Type u} (I : L → Type v) :
    DigitFamily I ↔ HasGraph I :=
  ⟨graph_of_digits em, digits_of_graph⟩

theorem DIGIT_COURT_IFF_AC (em : LogicEM) : DigitCourt.{u,v} ↔ GraphAC.{u,v} :=
  ⟨fun h L I hn => graph_of_digits em (h L I hn),
   fun h L I hn => digits_of_graph (h L I hn)⟩

/-- A typed function from a uniquely specified graph. In ZF a function
already is such a graph. This interface is only for Lean's data-valued form. -/
def UniqueAssembly : Prop :=
  ∀ (L : Type u) (I : L → Type v) (G : ∀ l, I l → Prop),
    IsGraph I G → ∃ f : (∀ l, I l), ∀ l, G l (f l)

def FunctionAC : Prop :=
  ∀ (L : Type u) (I : L → Type v), (∀ l, Nonempty (I l)) → Nonempty (∀ l, I l)

theorem graph_of_function_ac (h : FunctionAC.{u,v}) : GraphAC.{u,v} := by
  intro L I hn
  obtain ⟨f⟩ := h L I hn
  exact ⟨fun l i => i = f l, fun l => ⟨f l, rfl, fun _ hj => hj⟩⟩

theorem function_ac_of_graph (assemble : UniqueAssembly.{u,v}) (h : GraphAC.{u,v}) :
    FunctionAC.{u,v} := by
  intro L I hn
  obtain ⟨G, hG⟩ := h L I hn
  obtain ⟨f, _⟩ := assemble L I G hG
  exact ⟨f⟩

theorem graph_iff_function_ac (assemble : UniqueAssembly.{u,v}) :
    GraphAC.{u,v} ↔ FunctionAC.{u,v} :=
  ⟨function_ac_of_graph assemble, graph_of_function_ac⟩

end RoyalCourtChoice
