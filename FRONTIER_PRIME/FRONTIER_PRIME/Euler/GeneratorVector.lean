import FRONTIER_PRIME.Euler.GeneratorOrbit
import FRONTIER_PRIME.Euler.ArchLogs

/-! Generators indexed by nonzero ideals, with norm and unit coordinates. -/
namespace FrontierPrime.Expanded
open NumberField
set_option autoImplicit false
noncomputable section

variable {K : Type} [Field K] [NumberField K]
  (I : {I : Ideal (𝓞 K) // Ideal.absNorm I ≠ 0})

def generatorVector (δ : ℝ) : PlaceVector K :=
  normalizedLogs (IdealOrbit.gen K I : K)
    (Real.exp (δ / 2) * Ideal.absNorm (inverseClassRep K (idealClassOfNorm K I)).val)

theorem generatorVector_weight (δ : ℝ) :
    placeWeight (generatorVector I δ) = Real.log (Ideal.absNorm I.val : ℝ) - δ / 2 :=
  normalizedLogs_generator (IdealOrbit.gen_spec K I).1 I.property
    (Ideal.absNorm_ne_zero_of_nonZeroDivisors (inverseClassRep K (idealClassOfNorm K I)))
    (IdealOrbit.gen_spec K I).2.2 δ


end
end FrontierPrime.Expanded