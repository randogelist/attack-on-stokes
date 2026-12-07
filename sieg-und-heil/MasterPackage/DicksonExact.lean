import MasterPackage.ArithmeticSpecialisations

set_option autoImplicit false
noncomputable section

namespace MasterPackage.DicksonExact

open ChallengerDefinitions
open ArithmeticSpecialisations

/-!
# Exact Dickson tail-count sector

The finite positive-tail-count sector and literal Dickson cofinality are the
same qualitative statement.  A positive finite tail count supplies a witness;
conversely, a Dickson witness n beyond R makes the finite window [R,n] nonempty.
-/

/-- Literal Dickson cofinality gives a positive finite tail count. -/
theorem AFFINE_TAIL_PRIME_COUNT_POSITIVE_OF_DICKSON
    (h : FiniteAffineSystem.DicksonConjecture) :
    AffineTailPrimeCountPositiveSector := by
  classical
  intro S hEligible R
  obtain ⟨n, hRn, hPattern⟩ := h S hEligible R
  refine ⟨n, hRn, ?_⟩
  apply Finset.card_pos.mpr
  refine ⟨n, ?_⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hRn, le_rfl⟩, hPattern⟩

/-- The project-native affine-tail sector is exactly literal Dickson. -/
theorem DICKSON_IFF_AFFINE_TAIL_PRIME_COUNT_POSITIVE :
    FiniteAffineSystem.DicksonConjecture ↔
      AffineTailPrimeCountPositiveSector := by
  constructor
  · exact AFFINE_TAIL_PRIME_COUNT_POSITIVE_OF_DICKSON
  · exact AFFINE_TAIL_PRIME_COUNT_POSITIVE_TO_DICKSON

#print axioms MasterPackage.DicksonExact.DICKSON_IFF_AFFINE_TAIL_PRIME_COUNT_POSITIVE

end MasterPackage.DicksonExact
