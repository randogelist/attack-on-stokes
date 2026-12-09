import LanglandsAssembly.UniversalGrandRHBridge
import LanglandsAssembly.DedekindGrandRHBridge

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- The project uses the open critical strip with the unitary normalization. -/
def InCriticalStrip (s : ℂ) : Prop := 0 < s.re ∧ s.re < 1

/-- A zero-preserving cover, not an assumed implication between RH propositions.
An index may be selected separately for each zero. -/
def ZeroCover (small big : UniversalCompletedLFamily) : Prop :=
  ∀ L ρ, small.nontrivialZero L ρ →
    ∃ M : big.Object, big.nontrivialZero M ρ

theorem restrictRH {small big : UniversalCompletedLFamily}
    (C : ZeroCover small big) (h : UNIVERSAL_RH_PLUS big) :
    UNIVERSAL_RH_PLUS small := by
  intro L ρ hz
  obtain ⟨M, hM⟩ := C L ρ hz
  exact h M ρ hM

theorem ZeroCover.trans {A B C : UniversalCompletedLFamily}
    (hAB : ZeroCover A B) (hBC : ZeroCover B C) : ZeroCover A C := by
  intro L ρ hL
  obtain ⟨M, hM⟩ := hAB L ρ hL
  exact hBC M ρ hM

def grandMarked (F : LanglandsFamily) : UniversalCompletedLFamily where
  Object := F.Datum
  nontrivialZero := F.nontrivialZero

def dedekindMarked (K : DedekindFamily) : UniversalCompletedLFamily where
  Object := K.Field
  nontrivialZero := K.nontrivialZero

/-- A family with actual values on the strip. Its mathematical interpretation
as all Hecke/motivic objects still requires an independent realization. -/
structure StripLFamily where
  Object : Type
  value : Object → ℂ → ℂ
  holomorphic : ∀ L, DifferentiableOn ℂ (value L) {s | InCriticalStrip s}
  nonzero : ∀ L, ∃ s, InCriticalStrip s ∧ value L s ≠ 0

def StripLFamily.marked (F : StripLFamily) : UniversalCompletedLFamily where
  Object := F.Object
  nontrivialZero := fun L ρ => InCriticalStrip ρ ∧ F.value L ρ = 0

def StripLFamily.RH (F : StripLFamily) : Prop :=
  UNIVERSAL_RH_PLUS F.marked

end TheEndOfRH
