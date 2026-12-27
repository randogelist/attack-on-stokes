import Lean
import OddZetaTranscendence.Spine.Hoffman

namespace OddZetaTranscendence

/-- Every odd zeta value from zeta(3) onward is transcendental over the rationals. -/
theorem all_odd : Statement := by
  intro k hk
  cases k with
  | zero => omega
  | succ j =>
    rw [Nat.cast_succ, show 2 * ((j : ℂ) + 1) + 1 = 2 * (j : ℂ) + 3 by ring]
    exact coordinate j

theorem cofinal (N : ℕ) :
    ∃ k : ℕ, N < k ∧ Transcendental ℚ (riemannZeta (2 * (k : ℂ) + 1)) :=
  ⟨N + 1, Nat.lt_succ_self N, all_odd (N + 1) (Nat.succ_pos N)⟩

end OddZetaTranscendence

#print axioms OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta
#print axioms OddZetaTranscendence.coordinate
#print axioms OddZetaTranscendence.all_odd
#print axioms OddZetaTranscendence.cofinal

/- Check both the unfolded formula and the declaration of the frozen endpoint. -/
example : ∀ k : ℕ, 1 ≤ k →
    Transcendental ℚ (riemannZeta (2 * (k : ℂ) + 1)) :=
  OddZetaTranscendence.all_odd

open Lean in
run_cmd do
  let target := ``OddZetaTranscendence.all_odd
  let some (.thmInfo info) := (← getEnv).find? target
    | throwError "Expected the theorem OddZetaTranscendence.all_odd"
  unless info.levelParams.isEmpty && info.type == mkConst ``OddZetaTranscendence.Statement do
    throwError "The main theorem must have exactly the frozen statement as its type"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let checked : List Name :=
    [``OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta,
     ``OddZetaTranscendence.coordinate, target, ``OddZetaTranscendence.cofinal]
  for decl in checked do
    for ax in (← collectAxioms decl) do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
