import TheEndOfRH.Core.Family

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH

open LanglandsAssembly

/-- A represented completed family. Regularity distinguishes a value at
a genuine regular point from a totalized value at a pole. Its weight is
in arithmetic normalization. Exact identification with the mathematical
completion and full indexing coverage are independent obligations. -/
structure CompletedFamily where
  Object : Type
  value : Object → ℂ → ℂ
  regular : Object → ℂ → Prop
  weight : Object → ℝ
  regular_analytic : ∀ L s, regular L s → DifferentiableAt ℂ (value L) s
  nonzero : ∀ L, ∃ s, regular L s ∧ value L s ≠ 0

def CompletedFamily.ZeroLine (F : CompletedFamily) : Prop :=
  Nonempty F.Object ∧
    ∀ L s, F.regular L s → F.value L s = 0 →
      s.re = (F.weight L + 1) / 2

def CompletedFamily.UnitaryRH (F : CompletedFamily) : Prop :=
  Nonempty F.Object ∧
    (∀ L, F.weight L = 0) ∧
    ∀ L s, F.regular L s → F.value L s = 0 → s.re = (1 : ℝ) / 2

end TheEndOfRH.LiteratureRH
