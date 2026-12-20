import FRONTIER_PRIME.EffectiveSplitting.Fields

/-! Fix the number field's standard rational structures before introducing
the possibly different structures coming from a polynomial presentation. -/
namespace FrontierPrime

noncomputable abbrev fieldRatAlgebra (K : Type) [Field K] [NumberField K] :
    Algebra ℚ K := inferInstance

noncomputable abbrev fieldRatModule (K : Type) [Field K] [NumberField K] :
    Module ℚ K := inferInstance

end FrontierPrime
