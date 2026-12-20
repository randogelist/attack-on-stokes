import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.Relative

/-!
A finite chain of relative heat tests can start at any existing
field route. This statement does not postulate coverage of all fields.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.RadialHeat

open Filter
open scoped Topology

open NumberField TheEndOfRH LanglandsAssembly WX02.ClassTest WX03.Descent
open ClassDeficit (RelativeCompletion classIndex powerCount)
open Infrastructure (Embedded FieldCompletion Input)

variable {H T : Type} [Field H] [NumberField H] [Field T] [NumberField T]
variable {N J : ℕ → ℕ} {ℓ : ℕ}

theorem class_line (D : RelativeCompletion H T)
    (counts : ∀ p : Nat.Primes, primeCount H p = classIndex T ℓ * powerCount T ℓ p.val)
    (hi : Inversion D.value (samples (contrast H T)))
    (hN : Tendsto N atTop atTop) (hJ : Tendsto J atTop atTop)
    (test : SparseFloor (finiteSamples (classContrast T ℓ)) N J) :
    ∀ s : ℂ, D.value s = 0 → s.re = (1:ℝ)/2 := by
  apply relative_line D hi hN hJ
  rw [contrast_of_counts H T ℓ counts]
  exact test

theorem class_floor_of_coprime (h : (Nat.card (ClassGroup (𝓞 T))).Coprime ℓ)
    (N J : ℕ → ℕ) : SparseFloor (finiteSamples (classContrast T ℓ)) N J := by
  rw [classContrast_of_coprime T ℓ h]
  apply floor_of_nonneg
  intro n
  simpa only [finiteSamples, readWith_zero] using (le_refl (0 : ℝ))

theorem class_tests_iff (T : Type) [Field T] [NumberField T] (N J : ℕ → ℕ) :
    (∀ p : ℕ, p.Prime → SparseFloor (finiteSamples (classContrast T p)) N J) ↔
    ∀ p : ℕ, p.Prime → p ∣ Nat.card (ClassGroup (𝓞 T)) →
      SparseFloor (finiteSamples (classContrast T p)) N J := by
  constructor
  · exact fun h p hp _ => h p hp
  · intro h p hp
    by_cases hd : p ∣ Nat.card (ClassGroup (𝓞 T))
    · exact h p hp hd
    · exact class_floor_of_coprime (hp.coprime_iff_not_dvd.mpr hd).symm N J

structure HeatStep (H T : Type) [Field H] [NumberField H] [Field T] [NumberField T] where
  completion : RelativeCompletion H T
  gamma : GammaData
  shifts : ∀ i, 0 ≤ (gamma.shift i).re
  arch : ∀ s : ℂ, 1 < s.re →
    completion.arch s = exponential gamma s * gammaProd gamma s
  inversion : Inversion completion.value (samples (contrast H T))
  start : ℕ → ℕ
  width : ℕ → ℕ
  grows : Tendsto start atTop atTop
  widens : Tendsto width atTop atTop
  test : SparseFloor (finiteSamples (contrast H T)) start width

theorem HeatStep.field (D : HeatStep H T) (base : DedekindFieldRH T) : DedekindFieldRH H :=
  relative_field D.completion ((line_iff D.completion).mp
    (relative_line D.completion D.inversion D.grows D.widens D.test))
    D.gamma D.shifts D.arch base

/-- All three pre-existing field cases are retained. The starting field
of a relative step must already have a finite derivation. -/
inductive Route : ∀ (K : Type) [Field K] [NumberField K], Prop where
  | embedded {K : Type} [Field K] [NumberField K] (h : Embedded K) : Route K
  | tower {K : Type} [Field K] [NumberField K] (A : DedekindContinuation K)
      (h : WX02.Tower.Captured A.toLiteralValue) : Route K
  | absolute {K : Type} [Field K] [NumberField K] (A : FieldCompletion K)
      (h : Input A.object) : Route K
  | relative {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
      (step : HeatStep K L) (base : Route L) : Route K

theorem Route.field (h : Route H) : DedekindFieldRH H := by
  induction h with
  | embedded e => exact e.field
  | tower A t => exact Infrastructure.field_of_tower A t
  | absolute A p => exact A.field p
  | relative D _ ih => exact D.field ih

def Coverage : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ¬ Embedded K → Route K

theorem coverage_of_residual (old : Infrastructure.ResidualFieldData) : Coverage := by
  intro K f nf hk
  rcases old K hk with ⟨A,h⟩ | ⟨A,h⟩
  · exact .tower A h
  · exact .absolute A h

theorem all_fields (cover : Coverage) : ALL_FIELD_DEDEKIND_RH := by
  intro K f nf
  by_cases h : Embedded K
  · exact h.field
  · exact (cover K h).field

#print axioms class_line
#print axioms class_tests_iff
#print axioms HeatStep.field
#print axioms Route.field
#print axioms coverage_of_residual

end Secondgen.Admission.OddURH.RadialHeat

end
