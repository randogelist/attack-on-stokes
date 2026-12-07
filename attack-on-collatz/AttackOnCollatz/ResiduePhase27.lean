import AttackOnCollatz.ResiduePotential27

/-!
# Finite phase decomposition of the modulo-27 automaton

After leaving the section state `20`, the reachable nonterminal residues are

    {10,5,16}
    ∪ {1,2,4,7,8,11,14,17,19,22,23,25}
    ∪ {26,13}.

The finite phase ranks are

    10 ↦ 5, 5 ↦ 4, 16 ↦ 3,
    large recurrent core ↦ 2,
    26 ↦ 1, 13 ↦ 0.

Every transition that does not return to `20` either lowers this phase, stays
inside the large recurrent core, or is the odd self-loop at residue `26`.
The theorem is a finite exhaustive verification of the exact automaton.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- Reachable nonterminal residues after leaving `20 mod 27`. -/
def InteriorResidue27 (r : ℕ) : Prop :=
  r % 27 = 1 ∨ r % 27 = 2 ∨ r % 27 = 4 ∨ r % 27 = 5 ∨
  r % 27 = 7 ∨ r % 27 = 8 ∨ r % 27 = 10 ∨ r % 27 = 11 ∨
  r % 27 = 13 ∨ r % 27 = 14 ∨ r % 27 = 16 ∨ r % 27 = 17 ∨
  r % 27 = 19 ∨ r % 27 = 22 ∨ r % 27 = 23 ∨ r % 27 = 25 ∨
  r % 27 = 26

/-- Coarse phase rank on the reachable nonterminal graph. -/
def residuePhase27 (r : ℕ) : ℕ :=
  match r % 27 with
  | 10 => 5
  | 5 => 4
  | 16 => 3
  | 1 | 2 | 4 | 7 | 8 | 11 | 14 | 17 | 19 | 22 | 23 | 25 => 2
  | 26 => 1
  | 13 => 0
  | _ => 0

/-- The nonterminal residue set is closed until a return to the section. -/
theorem residueStep27_interior_or_return
    (r parity : ℕ) (_hr : r < 27) (_hp : parity < 2)
    (hsrc : InteriorResidue27 r) :
    InteriorResidue27 (residueStep27 r parity) ∨
      residueStep27 r parity = 20 := by
  interval_cases r <;> interval_cases parity
  all_goals
    try norm_num [InteriorResidue27, residueStep27] at hsrc
  all_goals
    norm_num [InteriorResidue27, residueStep27]

/-- Complete finite phase classification of every nonreturn transition. -/
theorem residueStep27_phase_classification
    (r parity : ℕ) (_hr : r < 27) (_hp : parity < 2)
    (hsrc : InteriorResidue27 r)
    (hnotReturn : residueStep27 r parity ≠ 20) :
    residuePhase27 (residueStep27 r parity) < residuePhase27 r ∨
      (LargeCoreResidue27 r ∧
        LargeCoreResidue27 (residueStep27 r parity)) ∨
      (r = 26 ∧ parity = 1 ∧ residueStep27 r parity = 26) := by
  interval_cases r <;> interval_cases parity
  all_goals
    try norm_num [InteriorResidue27, LargeCoreResidue27,
      residuePhase27, residueStep27] at hsrc
  all_goals
    try norm_num [InteriorResidue27, LargeCoreResidue27,
      residuePhase27, residueStep27] at hnotReturn
  all_goals
    norm_num [InteriorResidue27, LargeCoreResidue27,
      residuePhase27, residueStep27]

/-- Actual shortcut transitions inherit the finite phase classification. -/
theorem step_phase_classification {n : ℕ}
    (hsrc : InteriorResidue27 (n % 27))
    (hnotReturn : step n % 27 ≠ 20) :
    residuePhase27 (step n % 27) < residuePhase27 (n % 27) ∨
      (LargeCoreResidue27 (n % 27) ∧
        LargeCoreResidue27 (step n % 27)) ∨
      (n % 27 = 26 ∧ n % 2 = 1 ∧ step n % 27 = 26) := by
  have hr : n % 27 < 27 := Nat.mod_lt n (by norm_num)
  have hp : n % 2 < 2 := Nat.mod_lt n (by norm_num)
  have hclass := residueStep27_phase_classification
    (n % 27) (n % 2) hr hp hsrc
  rw [← step_mod_twentySeven] at hclass
  exact hclass hnotReturn

/-- Actual shortcut transitions stay in the interior until they return to the
section. -/
theorem step_interior_or_return {n : ℕ}
    (hsrc : InteriorResidue27 (n % 27)) :
    InteriorResidue27 (step n % 27) ∨ step n % 27 = 20 := by
  have hr : n % 27 < 27 := Nat.mod_lt n (by norm_num)
  have hp : n % 2 < 2 := Nat.mod_lt n (by norm_num)
  have hclosure := residueStep27_interior_or_return
    (n % 27) (n % 2) hr hp hsrc
  rwa [← step_mod_twentySeven] at hclosure

/-- Both exits from the section enter the certified interior graph. -/
theorem step_of_twentyModTwentySeven_interior {n : ℕ}
    (hsec : TwentyModTwentySeven n) :
    InteriorResidue27 (step n % 27) := by
  unfold TwentyModTwentySeven at hsec
  rw [step_mod_twentySeven, hsec]
  have hp : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hp with hp | hp <;>
    simp [hp, residueStep27, InteriorResidue27]

end AttackOnCollatz
