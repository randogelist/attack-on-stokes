import Mathlib

namespace FRONTIER10C.BorelCH

set_option autoImplicit false

abbrev W (I : Type) := ℕ → I

def CH : Prop :=
  Cardinal.mk ℝ = Cardinal.aleph 1

def BorelFibers {I : Type} [TopologicalSpace I]
    (c : W I → ℝ) : Prop :=
  ∀ r : ℝ, @MeasurableSet (W I) (borel (W I)) {x | c x = r}

def MonochromaticCopy {I : Type} [TopologicalSpace I]
    [DiscreteTopology I] (c : W I → ℝ) : Prop :=
  letI : MetricSpace (W I) :=
    PiNat.metricSpace (E := fun _ : ℕ => I)
  ∃ (e : W I → W I) (r : ℝ), Isometry e ∧ ∀ x, c (e x) = r

def BorelIsometry : Prop :=
  ∀ (I : Type) [TopologicalSpace I] [DiscreteTopology I],
    Cardinal.mk I = Cardinal.aleph 2 →
    ∀ c : W I → ℝ, BorelFibers c → MonochromaticCopy c

def T01_Forward : Prop := CH → BorelIsometry
def T02_Reverse : Prop := BorelIsometry → CH
def T03_Equivalence : Prop := CH ↔ BorelIsometry

end FRONTIER10C.BorelCH
