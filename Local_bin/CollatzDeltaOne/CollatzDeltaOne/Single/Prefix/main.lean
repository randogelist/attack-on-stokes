import CollatzDeltaOne.Single.Prefix.Logarithmic
import CollatzDeltaOne.Single.Prefix.Spine.Blocks

/-! Strict positivity for ordinary Collatz starts in [1,X] and a
finite witness bound with a logarithmic deadline. The fixed r7 constant is separate. -/
namespace CollatzDeltaOne.Single.Prefix
set_option autoImplicit false

theorem main : CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY :=
  positive_prefix

theorem all_prefixes :
    ∃ M : ℕ, 0 < M ∧ ∀ X : ℕ, ∃ T : ℕ, X ≤ M * (witnessed X T).card :=
  uniform_of_positive main

theorem block_input : BlockInput :=
  blocks_of_persistent persistent

theorem via_blocks : CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY :=
  positive_of_blocks block_input

end CollatzDeltaOne.Single.Prefix
