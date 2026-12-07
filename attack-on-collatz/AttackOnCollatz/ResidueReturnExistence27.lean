import AttackOnCollatz.ResiduePhase27
import AttackOnCollatz.AffineDefectValuation
import Mathlib.Data.Prod.Lex
import Mathlib.Order.RelClasses

/-!
# Unconditional first-return existence on the `20 mod 27` section

The exact residue automaton has three kinds of nonreturn steps:

* the finite residue phase decreases;
* the phase stays in the recurrent core and an explicit weighted natural
  potential decreases;
* the state is the odd self-loop at residue `26`, where the two-adic valuation
  of `n + 1` decreases.

These components form a well-founded lexicographic one-step measure. Therefore
every positive section point either reaches `1` or has an actual first positive
return to the section. This theorem establishes return existence only. It does
not prove that first returns descend, prove the capture clauses, or prove
Collatz.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- Fine one-step depth used inside one excursion away from `20 mod 27`. -/
def interiorDepth27 (n : ℕ) : ℕ :=
  if LargeCoreResidue27 (n % 27) then
    largeCoreWeight27 (n % 27) * n
  else if n % 27 = 26 then
    padicValNat 2 (n + 1)
  else
    0

/-- Coarse residue phase followed by the mode-specific fine depth. -/
def interiorMeasure27 (n : ℕ) : ℕ × ℕ :=
  (residuePhase27 (n % 27), interiorDepth27 n)

/-- Pull back the well-founded lexicographic order along `interiorMeasure27`. -/
def InteriorStepOrder27 : ℕ → ℕ → Prop :=
  InvImage
    (Prod.Lex (fun a b : ℕ => a < b) (fun a b : ℕ => a < b))
    interiorMeasure27

/-- The excursion measure is well-founded. -/
theorem interiorStepOrder27_wellFounded : WellFounded InteriorStepOrder27 := by
  exact (wellFounded_lt.prod_lex wellFounded_lt).invImage interiorMeasure27

/-- Every residue in the recurrent core has coarse phase two. -/
theorem residuePhase27_eq_two_of_largeCore {r : ℕ}
    (h : LargeCoreResidue27 r) : residuePhase27 r = 2 := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp [residuePhase27, h]

/-- Residue `26` is outside the recurrent core. -/
theorem not_largeCoreResidue27_of_mod_eq_twentySix {n : ℕ}
    (h : n % 27 = 26) : ¬ LargeCoreResidue27 (n % 27) := by
  simp [LargeCoreResidue27, h]

/-- One odd step inside the residue-26 self-loop consumes one unit of the exact
`2`-adic budget of `n + 1`. -/
theorem padicValNat_add_one_step_lt_of_twentySix_odd {n : ℕ}
    (hodd : n % 2 = 1) :
    padicValNat 2 (step n + 1) < padicValNat 2 (n + 1) := by
  have hstep0 := two_mul_step_odd n hodd
  have htransport : 2 ^ 1 * (step n + 1) = 3 * (n + 1) := by
    norm_num
    omega
  exact padicValNat_two_lt_of_dyadic_transport
    (k := 1) (A := 3)
    (by norm_num) (by norm_num) (by omega) (by omega) htransport

/-- Every positive nonterminal interior step is strictly decreasing in the
lexicographic excursion measure. -/
theorem interiorMeasure27_step_lt {n : ℕ}
    (hn : 1 < n)
    (hsource : InteriorResidue27 (n % 27))
    (hnotReturn : step n % 27 ≠ 20) :
    Prod.Lex (fun a b : ℕ => a < b) (fun a b : ℕ => a < b)
      (interiorMeasure27 (step n)) (interiorMeasure27 n) := by
  rcases step_phase_classification hsource hnotReturn with
    hphase | hcore | hloop
  · apply Prod.lex_def.mpr
    exact Or.inl hphase
  · rcases hcore with ⟨hsourceCore, htargetCore⟩
    apply Prod.lex_def.mpr
    right
    constructor
    · exact (residuePhase27_eq_two_of_largeCore htargetCore).trans
        (residuePhase27_eq_two_of_largeCore hsourceCore).symm
    · unfold interiorDepth27
      rw [if_pos htargetCore, if_pos hsourceCore]
      exact largeCoreWeight27_step_descent hn hsourceCore htargetCore
  · rcases hloop with ⟨hsource26, hodd, htarget26⟩
    apply Prod.lex_def.mpr
    right
    constructor
    · simp [interiorMeasure27, residuePhase27, hsource26, htarget26]
    · have hsourceNotCore : ¬ LargeCoreResidue27 (n % 27) :=
        not_largeCoreResidue27_of_mod_eq_twentySix hsource26
      have htargetNotCore : ¬ LargeCoreResidue27 (step n % 27) :=
        not_largeCoreResidue27_of_mod_eq_twentySix htarget26
      unfold interiorDepth27
      rw [if_neg htargetNotCore, if_pos htarget26,
        if_neg hsourceNotCore, if_pos hsource26]
      exact padicValNat_add_one_step_lt_of_twentySix_odd hodd

/-- A positive interior state eventually reaches `1` or hits the section at a
positive time. -/
theorem interior_reachesOne_or_hits_twentyModTwentySeven :
    ∀ n : ℕ, 0 < n → InteriorResidue27 (n % 27) →
      ReachesOne n ∨
        ∃ k : ℕ, 0 < k ∧ TwentyModTwentySeven (iterate k n) := by
  intro n
  refine interiorStepOrder27_wellFounded.induction n ?_
  intro n ih hn hsource
  by_cases hone : n = 1
  · left
    subst n
    exact ⟨0, rfl⟩
  have hnOne : 1 < n := by omega
  by_cases hreturn : TwentyModTwentySeven (step n)
  · right
    exact ⟨1, by omega, by simpa [iterate] using hreturn⟩
  have hnotReturn : step n % 27 ≠ 20 := by
    simpa [FrontierSuper.TwentyModTwentySeven] using hreturn
  have htarget : InteriorResidue27 (step n % 27) :=
    (step_interior_or_return hsource).resolve_right hnotReturn
  have hstepPos : 0 < step n := by
    rw [step_eq_frontier]
    exact FrontierSuper.shortcut_pos hn
  have hdecrease : InteriorStepOrder27 (step n) n := by
    exact interiorMeasure27_step_lt hnOne hsource hnotReturn
  rcases ih (step n) hdecrease hstepPos htarget with hreach | hhit
  · left
    obtain ⟨k, hk⟩ := hreach
    exact ⟨k + 1, by simpa [iterate] using hk⟩
  · right
    obtain ⟨k, hk, hsection⟩ := hhit
    exact ⟨k + 1, by omega, by simpa [iterate] using hsection⟩

/-- Every positive point of the selected section either reaches one or has an
actual first positive return to the section. -/
theorem section_reachesOne_or_firstReturn27 {n : ℕ}
    (hsection : TwentyModTwentySeven n) :
    ReachesOne n ∨ ∃ m : ℕ, FirstReturn27 m n := by
  classical
  have hn : 0 < n := FrontierSuper.twentyModTwentySeven_pos hsection
  have hstepPos : 0 < step n := by
    rw [step_eq_frontier]
    exact FrontierSuper.shortcut_pos hn
  have hinterior : InteriorResidue27 (step n % 27) :=
    step_of_twentyModTwentySeven_interior hsection
  rcases interior_reachesOne_or_hits_twentyModTwentySeven
      (step n) hstepPos hinterior with hreach | hhit
  · left
    obtain ⟨k, hk⟩ := hreach
    exact ⟨k + 1, by simpa [iterate] using hk⟩
  · obtain ⟨k, hk, hsectionK⟩ := hhit
    have hpositiveHit :
        ∃ t : ℕ, 0 < t ∧ TwentyModTwentySeven (iterate t n) := by
      exact ⟨k + 1, by omega, by simpa [iterate] using hsectionK⟩
    let t := Nat.find hpositiveHit
    have ht :
        0 < t ∧ TwentyModTwentySeven (iterate t n) := by
      simpa [t] using Nat.find_spec hpositiveHit
    right
    refine ⟨iterate t n, hsection, ht.2, t, ht.1, rfl, ?_⟩
    intro j hj hjt hjsection
    have hminimal :
        ¬ (0 < j ∧ TwentyModTwentySeven (iterate j n)) :=
      Nat.find_min hpositiveHit (by simpa [t] using hjt)
    exact hminimal ⟨hj, hjsection⟩

/-- A bad section point has a first return without invoking the global capture
hypothesis a second time. -/
theorem firstReturn27_of_bad_section_without_recapture {n : ℕ}
    (hsection : TwentyModTwentySeven n)
    (hbad : FrontierSuper.Bad n) :
    ∃ m : ℕ, FirstReturn27 m n := by
  rcases section_reachesOne_or_firstReturn27 hsection with hreach | hreturn
  · exact (hbad ((reachesOne_iff_frontier n).1 hreach)).elim
  · exact hreturn

end AttackOnCollatz
