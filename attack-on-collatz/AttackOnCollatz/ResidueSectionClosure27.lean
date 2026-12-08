import AttackOnCollatz.ResidueReturnExistence27

/-!
# Section closure without repeated capture

`ResidueReturnExistence27` proves unconditionally that every positive point of
the `20 mod 27` section either reaches `1` or has a first return. Therefore
well-foundedness of the first-return relation closes every section point without
using the global bad-orbit capture hypothesis inside the induction.

The global Collatz front door still needs capture once, to move an arbitrary bad
orbit into the section. No capture statement or return-ranking theorem is
proved here.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- Abstract first-return well-foundedness alone closes every point already in
the selected section. -/
theorem section_reachesOne_of_wellFoundedFirstReturn27_noRecapture
    (hWF : WellFounded FrontierSuper.FirstReturn27) :
    ∀ n : ℕ, TwentyModTwentySeven n → ReachesOne n := by
  intro n
  let P : ℕ → Prop := fun x => TwentyModTwentySeven x → ReachesOne x
  change P n
  refine WellFounded.induction hWF n ?_
  intro n ih
  change TwentyModTwentySeven n → ReachesOne n
  intro hsection
  rcases section_reachesOne_or_firstReturn27 hsection with hreach | hreturn
  · exact hreach
  · obtain ⟨m, hret⟩ := hreturn
    have hmReach : ReachesOne m := (ih m hret) hret.2.1
    obtain ⟨_hn, _hm, steps, _hsteps, hhit, _hfirst⟩ := hret
    have hmFrontier : FrontierSuper.ReachesOne m :=
      (reachesOne_iff_frontier m).1 hmReach
    have hiterFrontier :
        FrontierSuper.ReachesOne
          (FrontierSuper.iter FrontierSuper.shortcut steps n) := by
      rwa [hhit]
    exact (reachesOne_iff_frontier n).2
      (FrontierSuper.reachesOne_of_reachesOne_iter n steps hiterFrontier)

/-- Global bad-orbit capture is used exactly once: to enter the section. The
section induction itself is supplied by the unconditional residue-return
existence theorem and abstract first-return well-foundedness. -/
theorem BAD_CAPTURE_ONCE_AND_WELLFOUNDED_FIRST_RETURN_27_IMPLIES_COLLATZ
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (hWF : WellFounded FrontierSuper.FirstReturn27) : CollatzConjecture := by
  intro n hn
  by_contra hbad
  have hbadFrontier : FrontierSuper.Bad n := by
    intro hreach
    exact hbad ((reachesOne_iff_frontier n).2 hreach)
  obtain ⟨k, hsection⟩ := hCapture n hn hbadFrontier
  have htargetReach :
      ReachesOne (FrontierSuper.iter FrontierSuper.shortcut k n) :=
    section_reachesOne_of_wellFoundedFirstReturn27_noRecapture
      hWF _ hsection
  have htargetFrontier :
      FrontierSuper.ReachesOne
        (FrontierSuper.iter FrontierSuper.shortcut k n) :=
    (reachesOne_iff_frontier _).1 htargetReach
  have hsourceFrontier : FrontierSuper.ReachesOne n :=
    FrontierSuper.reachesOne_of_reachesOne_iter n k htargetFrontier
  exact hbad ((reachesOne_iff_frontier n).2 hsourceFrontier)

/-- The same strengthened section closure exposed through the two explicit
Monks-style capture clauses. -/
theorem MONKS_ONCE_AND_WELLFOUNDED_FIRST_RETURN_27_IMPLIES_COLLATZ
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (hWF : WellFounded FrontierSuper.FirstReturn27) : CollatzConjecture :=
  BAD_CAPTURE_ONCE_AND_WELLFOUNDED_FIRST_RETURN_27_IMPLIES_COLLATZ
    (FrontierSuper.badOrbitHitsTwentyModTwentySeven_of_divergent_and_cycle
      hdiv hcycle)
    hWF

end AttackOnCollatz
