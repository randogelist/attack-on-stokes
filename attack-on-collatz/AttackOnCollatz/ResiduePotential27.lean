import AttackOnCollatz.ResidueAutomaton27

/-!
# Weighted descent on the recurrent modulo-27 core

The nonterminal residue automaton contains a twelve-state recurrent component

    {1,2,4,7,8,11,14,17,19,22,23,25}.

Every directed cycle in this component has shortcut multiplier below one.  The
integer weights below give a local certificate: whenever one shortcut step
stays inside the component, the weighted value strictly decreases, except for
the terminal value `1` itself.

This reduces infinite avoidance of the section to the separate residue-26 odd
self-loop, which is controlled by the verified two-adic odd-run budget.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- The large recurrent component of the modulo-27 automaton. -/
def LargeCoreResidue27 (r : ℕ) : Prop :=
  r % 27 = 1 ∨ r % 27 = 2 ∨ r % 27 = 4 ∨ r % 27 = 7 ∨
  r % 27 = 8 ∨ r % 27 = 11 ∨ r % 27 = 14 ∨ r % 27 = 17 ∨
  r % 27 = 19 ∨ r % 27 = 22 ∨ r % 27 = 23 ∨ r % 27 = 25

/-- Integer Lyapunov weight on the recurrent component. -/
def largeCoreWeight27 (r : ℕ) : ℕ :=
  match r % 27 with
  | 1 => 7
  | 2 => 4
  | 4 => 3
  | 7 => 7
  | 8 => 2
  | 11 => 4
  | 14 => 4
  | 17 => 2
  | 19 => 7
  | 22 => 3
  | 23 => 4
  | 25 => 7
  | _ => 1

/-- Reduction modulo `54` determines reduction modulo `27`. -/
theorem mod_twentySeven_eq_mod_fiftyFour_mod (n : ℕ) :
    n % 27 = (n % 54) % 27 := by
  omega

/-- Reduction modulo `54` determines parity. -/
theorem mod_two_eq_mod_fiftyFour_mod (n : ℕ) :
    n % 2 = (n % 54) % 2 := by
  omega

/-- The explicit recurrent-core weights strictly decrease on every internal
one-step transition, except at the terminal value `1`. -/
theorem largeCoreWeight27_step_lt {n : ℕ}
    (hn : 0 < n) (hne : n ≠ 1)
    (hsource : LargeCoreResidue27 (n % 27))
    (htarget : LargeCoreResidue27 (step n % 27)) :
    largeCoreWeight27 (step n % 27) * step n <
      largeCoreWeight27 (n % 27) * n := by
  have h27 := mod_twentySeven_eq_mod_fiftyFour_mod n
  have h2 := mod_two_eq_mod_fiftyFour_mod n
  have hstep27 := step_mod_twentySeven n
  rw [hstep27, h27, h2] at htarget ⊢
  rw [h27] at hsource
  have h54 : n % 54 < 54 := Nat.mod_lt n (by norm_num)
  interval_cases hres : n % 54
  all_goals
    norm_num [LargeCoreResidue27, largeCoreWeight27,
      residueStep27, step] at hsource
  all_goals
    norm_num [LargeCoreResidue27, largeCoreWeight27,
      residueStep27, step] at htarget
  all_goals
    norm_num [LargeCoreResidue27, largeCoreWeight27,
      residueStep27, step] at ⊢
  all_goals omega

/-- No positive nonterminal orbit can remain forever in the large recurrent
component while avoiding the value `1`: its weighted natural potential would
strictly decrease at every step. -/
theorem largeCoreWeight27_step_descent {n : ℕ}
    (hn : 1 < n)
    (hsource : LargeCoreResidue27 (n % 27))
    (htarget : LargeCoreResidue27 (step n % 27)) :
    largeCoreWeight27 (step n % 27) * step n <
      largeCoreWeight27 (n % 27) * n :=
  largeCoreWeight27_step_lt (by omega) (by omega) hsource htarget

end AttackOnCollatz
