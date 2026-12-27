import FRONTIER10C.BorelCH.main

namespace FRONTIER10C.BorelCH

set_option autoImplicit false

def StrongMeasureZero (S : Set ℝ) : Prop :=
  ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) →
    ∃ a : ℕ → ℝ, S ⊆ ⋃ n, Set.Ioo (a n) (a n + ε n)

def BorelConjecture : Prop :=
  ∀ S : Set ℝ, StrongMeasureZero S → S.Countable

def T04_Sierpinski : Prop :=
  CH → ¬ BorelConjecture

def T05_IsometryCounterexample : Prop :=
  BorelIsometry → ¬ BorelConjecture

def T06_Chain : Prop :=
  (BorelIsometry ↔ CH) ∧ T04_Sierpinski ∧ T05_IsometryCounterexample

theorem chain_of_sierpinski (h : T04_Sierpinski) : T06_Chain :=
  ⟨ch_iff_borelIsometry.symm, h,
    fun hi => h (ch_iff_borelIsometry.mpr hi)⟩

end FRONTIER10C.BorelCH
