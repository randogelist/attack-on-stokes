import AttackOnCollatz.LocalFirstReturn27
import AttackOnCollatz.DefectLexCertificate27
import AttackOnCollatz.TwoModNineCapture
import ZeroDensityClosure

/-!
# Minimal compatibility surface for the FRONTIER_A structural leaf

The historical module at this path pulled the full AHVR analytic chain.  The
FRONTIER_A structural leaf needs only ordinary/shortcut reachability, local
first-return recurrence, unconditional modulo-27 capture, and the checked
phase/depth order.  Keeping those declarations here prevents unrelated
analytic and Langlands modules from entering the leaf target's import cone.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- Ordinary Collatz step used by the frozen FRONTIER_A package. -/
abbrev publishedOrdinaryStep (n : ℕ) : ℕ :=
  CollatzBrutalChain.C n

/-- Ordinary Collatz iteration used by the frozen FRONTIER_A package. -/
abbrev publishedOrdinaryIter (k n : ℕ) : ℕ :=
  CollatzBrutalChain.iterate CollatzBrutalChain.C k n

/-- Ordinary reachability of one. -/
def PublishedOrdinaryReachesOne (n : ℕ) : Prop :=
  ∃ k : ℕ, publishedOrdinaryIter k n = 1

/-- Ordinary Collatz in the convention of the frozen FRONTIER_A package. -/
def PublishedOrdinaryCollatz : Prop :=
  ∀ n : ℕ, 0 < n → PublishedOrdinaryReachesOne n

private theorem minimalOrdinaryIter_add (a b n : ℕ) :
    publishedOrdinaryIter (a + b) n =
      publishedOrdinaryIter b (publishedOrdinaryIter a n) := by
  induction a generalizing n with
  | zero => rfl
  | succ a ih =>
      rw [Nat.succ_add]
      change publishedOrdinaryIter (a + b) (publishedOrdinaryStep n) =
        publishedOrdinaryIter b
          (publishedOrdinaryIter a (publishedOrdinaryStep n))
      exact ih (publishedOrdinaryStep n)

private theorem minimalOrdinary_step_simulates_shortcut (n : ℕ) :
    ∃ t : ℕ, publishedOrdinaryIter t n = step n := by
  by_cases h : n % 2 = 0
  · exact ⟨1, by
      simp [publishedOrdinaryIter, publishedOrdinaryStep,
        CollatzBrutalChain.iterate, CollatzBrutalChain.C, step, h]⟩
  · have heven : (3 * n + 1) % 2 = 0 := by omega
    exact ⟨2, by
      simp [publishedOrdinaryIter, publishedOrdinaryStep,
        CollatzBrutalChain.iterate, CollatzBrutalChain.C, step, h, heven]⟩

private theorem minimalOrdinaryIter_simulates_shortcutIter (k n : ℕ) :
    ∃ t : ℕ, publishedOrdinaryIter t n = iterate k n := by
  induction k generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
      obtain ⟨a, ha⟩ := minimalOrdinary_step_simulates_shortcut n
      obtain ⟨b, hb⟩ := ih (step n)
      refine ⟨a + b, ?_⟩
      rw [minimalOrdinaryIter_add, ha]
      simpa [iterate] using hb

private theorem shortcutIter_reaches_odd_of_minimalOrdinaryIter
    {n a k : ℕ} (haodd : a % 2 = 1)
    (h : publishedOrdinaryIter k n = a) :
    ∃ j : ℕ, iterate j n = a := by
  induction k generalizing n with
  | zero =>
      exact ⟨0, by simpa [publishedOrdinaryIter, iterate] using h⟩
  | succ k ih =>
      change publishedOrdinaryIter k (publishedOrdinaryStep n) = a at h
      obtain ⟨j, hj⟩ := ih h
      by_cases hn : n % 2 = 0
      · refine ⟨j + 1, ?_⟩
        change iterate j (step n) = a
        have hs : step n = publishedOrdinaryStep n := by
          simp [step, publishedOrdinaryStep, CollatzBrutalChain.C, hn]
        rw [hs]
        exact hj
      · have heven : (3 * n + 1) % 2 = 0 := by omega
        have hstepOrd : step (publishedOrdinaryStep n) = step n := by
          simp [publishedOrdinaryStep, CollatzBrutalChain.C, step, hn, heven]
        cases j with
        | zero =>
            have heq : publishedOrdinaryStep n = a := by
              simpa [iterate] using hj
            have hOrdEven : publishedOrdinaryStep n % 2 = 0 := by
              simp [publishedOrdinaryStep, CollatzBrutalChain.C, hn, heven]
            rw [heq] at hOrdEven
            omega
        | succ j =>
            refine ⟨j + 1, ?_⟩
            change iterate j (step n) = a
            have hj' : iterate j (step (publishedOrdinaryStep n)) = a := by
              simpa [iterate] using hj
            rw [hstepOrd] at hj'
            exact hj'

/-- Ordinary and shortcut reachability of one are equivalent. -/
theorem publishedOrdinaryReachesOne_iff_shortcutReachability (n : ℕ) :
    PublishedOrdinaryReachesOne n ↔ ∃ t : ℕ, iterate t n = 1 := by
  constructor
  · rintro ⟨k, hk⟩
    exact shortcutIter_reaches_odd_of_minimalOrdinaryIter
      (by norm_num : (1 : ℕ) % 2 = 1) hk
  · rintro ⟨k, hk⟩
    obtain ⟨t, ht⟩ := minimalOrdinaryIter_simulates_shortcutIter k n
    exact ⟨t, ht.trans hk⟩

/-- Ordinary and shortcut Collatz statements coincide. -/
theorem collatzConjecture_iff_publishedOrdinaryCollatz :
    CollatzConjecture ↔ PublishedOrdinaryCollatz := by
  constructor
  · intro h n hn
    exact (publishedOrdinaryReachesOne_iff_shortcutReachability n).2 (h n hn)
  · intro h n hn
    exact (publishedOrdinaryReachesOne_iff_shortcutReachability n).1 (h n hn)

private theorem reachesOne_iterate_iff_compat (k n : ℕ) :
    ReachesOne (iterate k n) ↔ ReachesOne n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      change ReachesOne (iterate k (step n)) ↔ ReachesOne n
      rw [ih]
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨j + 1, hj⟩
      · rintro ⟨j, hj⟩
        cases j with
        | zero =>
            have hn : n = 1 := by simpa [iterate] using hj
            subst n
            refine ⟨1, ?_⟩
            norm_num [iterate, step]
        | succ j =>
            exact ⟨j, hj⟩

/-- Deleting a finite orbit prefix preserves reachability of one. -/
theorem iterate_tail_reaches_one {n : ℕ}
    (h : ReachesOne n) (j : ℕ) :
    ∃ k : ℕ, iterate k (iterate j n) = 1 :=
  (reachesOne_iterate_iff_compat j n).2 h

/-- Concrete phase/depth pair attached to an integer. -/
def defectLexMeasure27
    (C : DefectLexReturnCertificate27) (n : ℕ) : ℕ × ℕ :=
  (C.phaseRank (C.stateOf n), C.depth n)

/-- Pullback of lexicographic natural descent. -/
def DefectLexOrder27
    (C : DefectLexReturnCertificate27) : ℕ → ℕ → Prop :=
  InvImage
    (Prod.Lex (fun a b : ℕ => a < b) (fun a b : ℕ => a < b))
    (defectLexMeasure27 C)

/-- The concrete certificate order is well-founded. -/
theorem wellFounded_defectLexOrder27
    (C : DefectLexReturnCertificate27) :
    WellFounded (DefectLexOrder27 C) := by
  unfold DefectLexOrder27
  exact WellFounded.onFun
    (wellFounded_lt.prod_lex wellFounded_lt)

/-- Every checked compatible edge strictly lowers the concrete measure. -/
theorem defectLexMeasure27_lt_of_checkedEdge
    {C : DefectLexReturnCertificate27}
    (hcheck : C.check = true)
    {edge : DefectLexReturnEdge27 C.stateCount}
    (hedge : edge ∈ C.edges)
    {m n : ℕ}
    (hcompatible : C.EdgeCompatible edge m n) :
    DefectLexOrder27 C m n := by
  unfold DefectLexOrder27 defectLexMeasure27
  unfold DefectLexReturnCertificate27.EdgeCompatible at hcompatible
  rcases hcompatible with ⟨hm, hn, hdynamic⟩
  have hedgeCheck : C.checkEdge edge = true :=
    defectLexCheckEdges_sound C C.edges hcheck edge hedge
  unfold DefectLexReturnCertificate27.checkEdge at hedgeCheck
  cases hkind : edge.kind with
  | phase =>
      simp only [hkind] at hedgeCheck hdynamic
      apply Prod.lex_def.mpr
      left
      have hphase := of_decide_eq_true hedgeCheck
      simpa [hm, hn] using hphase
  | depth =>
      simp only [hkind, Bool.and_eq_true] at hedgeCheck hdynamic
      apply Prod.lex_def.mpr
      right
      constructor
      · have hphase := of_decide_eq_true hedgeCheck.1
        simpa [hm, hn] using hphase
      · unfold DefectLexReturnCertificate27.depth
        exact padicValNat_two_lt_of_dyadic_transport
          (of_decide_eq_true hedgeCheck.2.1)
          (of_decide_eq_true hedgeCheck.2.2)
          hdynamic.1 hdynamic.2.1 hdynamic.2.2

end AttackOnCollatz
