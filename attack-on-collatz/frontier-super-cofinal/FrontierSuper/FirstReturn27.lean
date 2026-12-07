import FrontierSuper.Arithmetic

/-!
# First-return reduction on the section `20 mod 27`

This module isolates a constructive Collatz front door.  The two external
mathematical inputs remain explicit:

* every hypothetical bad positive orbit reaches `20 mod 27`;
* an explicit natural-valued ranking decreases at every first return to that
  section.

The module proves that these two inputs imply shortcut Collatz and hence the
ordinary positive-integer Collatz statement.  No literature theorem or ranking
certificate is asserted by definition.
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

/-- Data witnessing that `m` is the first positive return of `n` to
`20 mod 27`.  This lives in `Type` because its step count is used by the
subsequent arithmetic proof. -/
structure FirstReturn27 (m n : ℕ) where
  source_mem : TwentyModTwentySeven n
  target_mem : TwentyModTwentySeven m
  steps : ℕ
  steps_pos : 0 < steps
  hits : iter shortcut steps n = m
  no_earlier :
    ∀ j : ℕ, 0 < j → j < steps →
      ¬ TwentyModTwentySeven (iter shortcut j n)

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
  have h := bad_iter hbad hret.steps
  rw [hret.hits] at h
  exact h

/-- Bad-orbit capture produces an actual first return from every bad section
point.  The first return is selected by the well-ordering of `ℕ`. -/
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
  refine ⟨iter shortcut t n, ?_⟩
  refine
    { source_mem := hsec
      target_mem := ht.2
      steps := t
      steps_pos := ht.1
      hits := rfl
      no_earlier := ?_ }
  intro j hj hlt hjsec
  have hmin :
      ¬ (0 < j ∧ TwentyModTwentySeven (iter shortcut j n)) :=
    Nat.find_min hhit (by simpa [t] using hlt)
  exact hmin ⟨hj, hjsec⟩

/-- A decreasing first-return ranking proves convergence for every point of the
selected section. -/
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
      ih (rank m) hmRank m rfl hret.target_mem
    exact (bad_of_firstReturn27 hbad hret) hmReach
  intro n hsec
  exact aux (rank n) n rfl hsec

/-- The two reduced inputs imply the shortcut Collatz conjecture. -/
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
