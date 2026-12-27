import Mathlib

namespace FRONTIER10C.BorelPartition

set_option autoImplicit false

/- Statement targets only. The alphabet is discrete and sequences
   carry the product topology. Empty slots allow fewer than ℵ_ω pieces. -/

variable {ι : Type}

def BorelSet [TopologicalSpace ι] (E : Set (ℕ → ι)) : Prop :=
  @MeasurableSet (ℕ → ι) (borel (ℕ → ι)) E

def CountableAlphabet (E : Set (ℕ → ι)) : Prop :=
  ∃ A : Set ι, A.Countable ∧ ∀ x ∈ E, ∀ n : ℕ, x n ∈ A

def SmallPartition [TopologicalSpace ι] (E : Set (ℕ → ι)) : Prop :=
  ∃ P : ι → Set (ℕ → ι),
    (∀ i, BorelSet (P i) ∧ CountableAlphabet (P i)) ∧
    (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
    (⋃ i, P i) = E

def ClosedCopy [TopologicalSpace ι] (E : Set (ℕ → ι)) : Prop :=
  ∃ f : (ℕ → ι) → (ℕ → ι),
    Topology.IsClosedEmbedding f ∧ Set.range f ⊆ E

/-- Exactly one of the two alternatives holds. -/
def T01_Dichotomy : Prop :=
  ∀ (I : Type) [TopologicalSpace I] [DiscreteTopology I],
    Cardinal.mk I = Cardinal.aleph Ordinal.omega0 →
    ∀ E : Set (ℕ → I), BorelSet E →
      (SmallPartition E ∨ ClosedCopy E) ∧
      ¬ (SmallPartition E ∧ ClosedCopy E)

/-- Only individual fibers are required to be Borel. -/
def T02_Monochromatic : Prop :=
  ∀ (I : Type) [TopologicalSpace I] [DiscreteTopology I],
    Cardinal.mk I = Cardinal.aleph Ordinal.omega0 →
    ∀ c : (ℕ → I) → I,
      (∀ a : I, BorelSet {x | c x = a}) →
      ∃ (f : (ℕ → I) → (ℕ → I)) (a : I),
        Topology.IsClosedEmbedding f ∧ ∀ x : ℕ → I, c (f x) = a

def T01_T02 : Prop :=
  T01_Dichotomy ∧ T02_Monochromatic

end FRONTIER10C.BorelPartition
