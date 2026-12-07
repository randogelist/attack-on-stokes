import FrontierSuper.Arithmetic

/-!
# First-return reduction on the section `20 mod 27`

This module isolates a constructive Collatz front door. The external capture
input remains explicit. Termination may be supplied either directly as
well-foundedness of the first-return relation or through a concrete
natural-valued ranking.

No literature theorem or ranking certificate is asserted by definition.
-/

set_option autoImplicit false
noncomputable section

namespace FrontierSuper

/-- The sparse section selected for the first-return reduction. -/
def TwentyModTwentySeven (n : ℕ) : Prop :=
  n % 27 = 20

/-- Every hypothetical bad positive orbit reaches the selected section. -/
def BadOrbitHitsTwentyModTwentySeven : Prop :=
  ∀ n : ℕ, 0 < n → Bad n →
    ∃ k : ℕ, TwentyModTwentySeven (iter shortcut k n)

/-- `m` is the first positive return of `n` to `20 mod 27`. -/
def FirstReturn27 (m n : ℕ) : Prop :=
  TwentyModTwentySeven n ∧
  TwentyModTwentySeven m ∧
  ∃ steps : ℕ,
    0 < steps ∧
    iter shortcut steps n = m ∧
    ∀ j : ℕ, 0 < j → j < steps →
      ¬ TwentyModTwentySeven (iter shortcut j n)

/-- The abstract termination target for the section return system. -/
def FirstReturnWellFounded27 : Prop :=
  WellFounded FirstReturn27

/-- A natural-valued termination certificate for the first-return relation. -/
def ReturnRanking27 (rank : ℕ → ℕ) : Prop :=
  ∀ ⦃m n : ℕ⦄, FirstReturn27 m n → rank m < rank n

theorem twentyModTwentySeven_pos {n : ℕ}
    (h : TwentyModTwentySeven n) : 0 < n := by
  unfold TwentyModTwentySeven at h
  omega

theorem twentyModTwentySeven_implies_twoModNine {n : ℕ}
    (h : TwentyModTwentySeven n) : n % 9 = 2 := by
  unfold TwentyModTwentySeven at h
  omega

theorem shortcut_pos {n : ℕ} (hn : 0 < n) : 0 < shortcut n := by
  unfold shortcut
  split <;> omega

/-- If a later iterate reaches one, then the original input reaches one. -/
theorem reachesOne_of_reachesOne_iter (n k : ℕ)
    (h : ReachesOne (iter shortcut k n)) : ReachesOne n := by
  obtain ⟨j, hj⟩ := h
  refine ⟨k + j, ?_⟩
  rw [iter_add]
  exact hj

/-- Badness is inherited by every forward shortcut iterate. -/
theorem bad_iter {n : ℕ} (h : Bad n) (k : ℕ) :
    Bad (iter shortcut k n) :=
  fun hreach => h (reachesOne_of_reachesOne_iter n k hreach)

/-- A first return of a bad source is bad. -/
theorem bad_of_firstReturn27 {m n : ℕ}
    (hbad : Bad n) (hret : FirstReturn27 m n) : Bad m := by
  obtain ⟨_hn, _hm, steps, _hsteps, hhit, _hfirst⟩ := hret
  have h := bad_iter hbad steps
  rw [hhit] at h
  exact h

/-- Bad-orbit capture produces an actual first return from every bad section
point. The first return is selected by the well-ordering of `ℕ`. -/
theorem firstReturn27_of_bad
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    {n : ℕ} (hn : 0 < n) (hsec : TwentyModTwentySeven n)
    (hbad : Bad n) : ∃ m : ℕ, FirstReturn27 m n := by
  classical
  have hnextBad : Bad (shortcut n) := by
    have h := bad_iter hbad 1
    simpa [iter] using h
  obtain ⟨k, hk⟩ := hCapture (shortcut n) (shortcut_pos hn) hnextBad
  have hhit :
      ∃ t : ℕ, 0 < t ∧ TwentyModTwentySeven (iter shortcut t n) := by
    refine ⟨k + 1, by omega, ?_⟩
    simpa [iter] using hk
  let t := Nat.find hhit
  have ht :
      0 < t ∧ TwentyModTwentySeven (iter shortcut t n) := by
    simpa [t] using Nat.find_spec hhit
  refine ⟨iter shortcut t n, hsec, ht.2, t, ht.1, rfl, ?_⟩
  intro j hj hlt hjsec
  have hmin :
      ¬ (0 < j ∧ TwentyModTwentySeven (iter shortcut j n)) :=
    Nat.find_min hhit (by simpa [t] using hlt)
  exact hmin ⟨hj, hjsec⟩

/-- Abstract well-foundedness of the first-return relation proves convergence
for every point of the selected section. -/
theorem section_reachesOne_of_wellFoundedFirstReturn27
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (hWF : WellFounded FirstReturn27) :
    ∀ n : ℕ, TwentyModTwentySeven n → ReachesOne n := by
  intro n
  let P : ℕ → Prop := fun x => TwentyModTwentySeven x → ReachesOne x
  change P n
  refine WellFounded.induction hWF n ?_
  intro n ih
  change TwentyModTwentySeven n → ReachesOne n
  intro hsec
  by_contra hbad
  obtain ⟨m, hret⟩ := firstReturn27_of_bad hCapture
    (twentyModTwentySeven_pos hsec) hsec hbad
  have hmReach : ReachesOne m := (ih m hret) hret.2.1
  exact (bad_of_firstReturn27 hbad hret) hmReach

/-- Bad-orbit capture plus abstract first-return termination implies shortcut
Collatz. -/
theorem BAD_CAPTURE_AND_WELLFOUNDED_FIRST_RETURN_27_IMPLIES_SHORTCUT_COLLATZ
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (hWF : WellFounded FirstReturn27) : ShortcutCollatz := by
  intro n hn
  by_contra hbad
  obtain ⟨k, hsec⟩ := hCapture n hn hbad
  have htargetBad : Bad (iter shortcut k n) := bad_iter hbad k
  exact htargetBad
    (section_reachesOne_of_wellFoundedFirstReturn27 hCapture hWF _ hsec)

/-- Ordinary Collatz follows from the abstract first-return termination target. -/
theorem BAD_CAPTURE_AND_WELLFOUNDED_FIRST_RETURN_27_IMPLIES_COLLATZ
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (hWF : WellFounded FirstReturn27) : Collatz :=
  shortcut_implies_collatz
    (BAD_CAPTURE_AND_WELLFOUNDED_FIRST_RETURN_27_IMPLIES_SHORTCUT_COLLATZ
      hCapture hWF)

/-- A decreasing natural-valued first-return ranking proves convergence for
every point of the selected section. -/
theorem section_reachesOne_of_returnRanking27
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (rank : ℕ → ℕ) (hRank : ReturnRanking27 rank) :
    ∀ n : ℕ, TwentyModTwentySeven n → ReachesOne n := by
  classical
  have aux : ∀ r : ℕ, ∀ n : ℕ, rank n = r →
      TwentyModTwentySeven n → ReachesOne n := by
    intro r
    refine Nat.strongRecOn r ?_
    intro r ih n hr hsec
    by_contra hbad
    obtain ⟨m, hret⟩ := firstReturn27_of_bad hCapture
      (twentyModTwentySeven_pos hsec) hsec hbad
    have hmRank : rank m < r := by
      calc
        rank m < rank n := hRank hret
        _ = r := hr
    have hmReach : ReachesOne m :=
      ih (rank m) hmRank m rfl hret.2.1
    exact (bad_of_firstReturn27 hbad hret) hmReach
  intro n hsec
  exact aux (rank n) n rfl hsec

/-- The natural-valued ranking specialization implies shortcut Collatz. -/
theorem BAD_CAPTURE_AND_RETURN_RANKING_27_IMPLIES_SHORTCUT_COLLATZ
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (rank : ℕ → ℕ) (hRank : ReturnRanking27 rank) : ShortcutCollatz := by
  classical
  intro n hn
  by_contra hbad
  obtain ⟨k, hsec⟩ := hCapture n hn hbad
  have htargetBad : Bad (iter shortcut k n) := bad_iter hbad k
  exact htargetBad
    (section_reachesOne_of_returnRanking27 hCapture rank hRank _ hsec)

/-- Ordinary Collatz follows through the already proved shortcut simulation. -/
theorem BAD_CAPTURE_AND_RETURN_RANKING_27_IMPLIES_COLLATZ
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (rank : ℕ → ℕ) (hRank : ReturnRanking27 rank) : Collatz :=
  shortcut_implies_collatz
    (BAD_CAPTURE_AND_RETURN_RANKING_27_IMPLIES_SHORTCUT_COLLATZ
      hCapture rank hRank)

end FrontierSuper
