import Emperor.Homeo
import Emperor.Weight

/-! Intrinsic admission and uniqueness for arbitrary functions on the three-prime group. -/
namespace Emperor

open SingularClosure

noncomputable section

/-- All four tests are expressed directly on the positive rational group. -/
def Admissible (b : ArithmeticCoeff) : Prop :=
  EuclideanRapid b ∧ ArithmeticReality b ∧ ArithmeticMeanZero b ∧ ArithmeticSolenoidal b

theorem admissible_iff_existsUnique (b : ArithmeticCoeff) :
    Admissible b ↔ ∃! a : SmoothField,
      ∀ g : PrimeIndex, ∀ i : Fin 3, datumFourierCoeff a.val (valuation g) i = b g i := by
  constructor
  · rintro ⟨hr, hreal, hzero, hsol⟩
    let v : ArithmeticField := ⟨b, (arithmeticRapid_iff_euclideanRapid b).2 hr,
      hreal, hzero, hsol⟩
    refine ⟨arithmeticHomeomorph.symm v, ?_, ?_⟩
    · intro g i
      exact congrArg (fun c : ArithmeticField => c.val g i)
        (arithmeticHomeomorph.apply_symm_apply v)
    · intro a ha
      apply arithmeticHomeomorph.injective
      rw [arithmeticHomeomorph.apply_symm_apply]
      apply Subtype.ext
      exact funext (fun g => funext (ha g))
  · rintro ⟨a, ha, _⟩
    have h : (arithmeticHomeomorph a).val = b := funext (fun g => funext (ha g))
    rw [← h]
    exact ⟨(arithmeticRapid_iff_euclideanRapid _).1 (arithmeticHomeomorph a).property.1,
      (arithmeticHomeomorph a).property.2⟩

end
end Emperor
