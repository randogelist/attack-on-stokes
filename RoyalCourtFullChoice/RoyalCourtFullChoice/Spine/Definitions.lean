import Init

/-! Predicates for signed words, selections by graphs and first elements. -/

set_option autoImplicit false

namespace RoyalCourt.FullChoice

universe u

abbrev Part (X : Type u) := X → Prop
abbrev Family (X : Type u) := Part X → Prop
abbrev Selector (X : Type u) := Part X → X → Prop
abbrev Coloring (X : Type u) := Part X → Part X → Prop

variable {X : Type u}

def Selects (C : Selector X) : Prop :=
  (∀ (A : Part X) (x : X), C A x → A x) ∧
  (∀ A : Part X, (∃ x, A x) → ∃ x, C A x) ∧
  (∀ (A : Part X) (x y : X), C A x → C A y → x = y)

def Separated (P N : Part X) : Prop :=
  ∀ x, P x → N x → False

/-- Only disjoint, nonempty signed words are queried in the first clause.
The second clause forces at most one red orientation of each word. -/
def Valid (red : Coloring X) : Prop :=
  (∀ P N, Separated P N → (∃ x, P x ∨ N x) → red P N ∨ red N P) ∧
  (∀ F : Part X → Part X → Prop,
    (∃ P N, F P N) →
    (∀ P N, F P N → red P N) →
    ∃ i, (∃ P N, F P N ∧ P i) ∧ (∀ P N, F P N → ¬ N i))

/-- Each inhabited subset has a first point with no incoming edge
and an outgoing edge to every distinct point of that subset. -/
def FirstOnAll (r : X → X → Prop) : Prop :=
  ∀ A : Part X, (∃ x, A x) →
    ∃ x, A x ∧ (∀ y, A y → ¬ r y x) ∧ (∀ y, A y → x ≠ y → r x y)

def singletonPart (x : X) : Part X := fun y => y = x

def edge (red : Coloring X) (x y : X) : Prop :=
  red (singletonPart x) (singletonPart y)

def earlierPositive (r : X → X → Prop) (P N : Part X) : Prop :=
  ∃ x, P x ∧ ∀ y, N y → r x y

def minimalGraph (r : X → X → Prop) (A : Part X) (x : X) : Prop :=
  A x ∧ ∀ y, A y → ¬ r y x

def FullGraphChoice : Prop :=
  ∀ X : Type u, ∃ C : Selector X, Selects C

def CourtColoring : Prop :=
  ∀ X : Type u, ∃ red : Coloring X, Valid red

/-- The family version of AC. The graph lives in I × X.
All sets in a set-indexed family can be viewed in their union X. -/
def IndexedGraphChoice : Prop :=
  ∀ (I X : Type u) (A : I → Part X),
    (∀ i, ∃ x, A i x) →
      ∃ G : I → X → Prop,
        (∀ i x, G i x → A i x) ∧
        (∀ i, ∃ x, G i x) ∧
        (∀ i x y, G i x → G i y → x = y)

/-- A strict order satisfying the least-element property for every inhabited predicate. -/
def StrictOrderWithMinima (r : X → X → Prop) : Prop :=
  (∀ x, ¬ r x x) ∧
  (∀ x y z, r x y → r y z → r x z) ∧
  (∀ x y, x ≠ y → r x y ∨ r y x) ∧
  FirstOnAll r

def CourtWellOrdering : Prop :=
  ∀ X : Type u, ∃ r : X → X → Prop, StrictOrderWithMinima r

/-- Enforce that no pair outside the signed-word domain is red. -/
def ExactColoring (red : Coloring X) : Prop :=
  Valid red ∧ ∀ P N, red P N → Separated P N ∧ (∃ i, P i ∨ N i)

def SignedCourtColoring : Prop :=
  ∀ X : Type u, ∃ red : Coloring X, ExactColoring red

end RoyalCourt.FullChoice
