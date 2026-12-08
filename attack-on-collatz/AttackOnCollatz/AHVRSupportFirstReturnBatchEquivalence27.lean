import AttackOnCollatz.AHVRSupportFirstReturnBatches27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Exact existence form of the cofinal section-batch front door

The preceding module proves that cofinal accepted section batches imply
Collatz. Conversely, under Collatz every finite section input has a finite path
to `1`, so a batch may use only the `reachesOne` constructor. Thus, for any
fixed defect certificate whose finite edge checker succeeds, cofinal accepted
section batches are exactly equivalent to Collatz.
-/

/-- Chosen finite reach-to-one time under the root Collatz statement. -/
noncomputable def collatzReachSteps27
    (hCollatz : CollatzConjecture) (n : ℕ) (hn : 0 < n) : ℕ :=
  Classical.choose (hCollatz n hn)

/-- The chosen reach time has the required endpoint. -/
theorem iterate_collatzReachSteps27
    (hCollatz : CollatzConjecture) (n : ℕ) (hn : 0 < n) :
    iterate (collatzReachSteps27 hCollatz n hn) n = 1 :=
  Classical.choose_spec (hCollatz n hn)

/-- Every input in a finite section-input set is positive. -/
theorem sectionInput27_pos {X : ℕ} (i : ↥(sectionInputs27 X)) :
    0 < i.1 := by
  have hsection : TwentyModTwentySeven i.1 :=
    (Finset.mem_filter.mp i.2).2
  exact FrontierSuper.twentyModTwentySeven_pos hsection

/-- Every input in a finite section-input set lies in the selected section. -/
theorem sectionInput27_section {X : ℕ} (i : ↥(sectionInputs27 X)) :
    TwentyModTwentySeven i.1 :=
  (Finset.mem_filter.mp i.2).2

/-- A section point cannot reach one in zero shortcut steps. -/
theorem collatzReachSteps27_pos
    (hCollatz : CollatzConjecture) {n : ℕ} (hn : 0 < n)
    (hsection : TwentyModTwentySeven n) :
    0 < collatzReachSteps27 hCollatz n hn := by
  by_contra hnot
  have hzero : collatzReachSteps27 hCollatz n hn = 0 :=
    Nat.eq_zero_of_not_pos hnot
  have hhit := iterate_collatzReachSteps27 hCollatz n hn
  rw [hzero] at hhit
  have hnOne : n = 1 := by
    simpa [iterate] using hhit
  subst n
  norm_num [TwentyModTwentySeven] at hsection

/-- Under Collatz, one finite batch is obtained by assigning a direct path to
one to every section input below the cutoff. -/
noncomputable def rawSectionOutcomeBatchOfCollatz27
    (C : DefectLexReturnCertificate27)
    (hCollatz : CollatzConjecture) (X : ℕ) :
    RawSectionOutcomeBatch27 C X where
  outcome := fun i =>
    RawSectionOutcome27.reachesOne
      (collatzReachSteps27 hCollatz i.1 (sectionInput27_pos i))

/-- Every batch constructed from Collatz passes the executable batch checker. -/
theorem rawSectionOutcomeBatchOfCollatz27_check
    (C : DefectLexReturnCertificate27)
    (hCollatz : CollatzConjecture) (X : ℕ) :
    (rawSectionOutcomeBatchOfCollatz27 C hCollatz X).check = true := by
  unfold RawSectionOutcomeBatch27.check
  apply List.all_eq_true.mpr
  intro i hi
  simp only [rawSectionOutcomeBatchOfCollatz27,
    RawSectionOutcome27.check, Bool.and_eq_true]
  constructor
  · exact decide_eq_true
      (collatzReachSteps27_pos hCollatz
        (sectionInput27_pos i) (sectionInput27_section i))
  · exact decide_eq_true
      (iterate_collatzReachSteps27 hCollatz i.1 (sectionInput27_pos i))

/-- Collatz supplies accepted finite section batches at every cutoff, hence in
particular at arbitrarily large cutoffs. -/
theorem cofinalCheckedSectionOutcomeBatches27_of_collatz
    (C : DefectLexReturnCertificate27)
    (hCollatz : CollatzConjecture) :
    CofinalCheckedSectionOutcomeBatches27 C := by
  intro X₀
  exact ⟨{
    cutoff := X₀
    cutoff_ge := le_rfl
    batch := rawSectionOutcomeBatchOfCollatz27 C hCollatz X₀
    checked := rawSectionOutcomeBatchOfCollatz27_check C hCollatz X₀
  }⟩

/-- Exact root-map equivalence for any fixed certificate whose finite edge
checker succeeds. -/
theorem collatzConjecture_iff_cofinalCheckedSectionOutcomeBatches27
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true) :
    CollatzConjecture ↔ CofinalCheckedSectionOutcomeBatches27 C := by
  constructor
  · exact cofinalCheckedSectionOutcomeBatches27_of_collatz C
  · exact COFINAL_CHECKED_DEFECT_LEX_SECTION_BATCHES_27_IMPLIES_COLLATZ
      C hcheck

/-- Published ordinary-map version of the exact cofinal-batch equivalence. -/
theorem publishedOrdinaryCollatz_iff_cofinalCheckedSectionOutcomeBatches27
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true) :
    PublishedOrdinaryCollatz ↔ CofinalCheckedSectionOutcomeBatches27 C :=
  collatzConjecture_iff_publishedOrdinaryCollatz.symm.trans
    (collatzConjecture_iff_cofinalCheckedSectionOutcomeBatches27 C hcheck)

/-- AHVR-facing name for the exact executable section-batch front door. -/
theorem AHVRPNT_COLLATZ_IFF_COFINAL_CHECKED_FIRST_RETURN_BATCHES_27
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true) :
    PublishedOrdinaryCollatz ↔ CofinalCheckedSectionOutcomeBatches27 C :=
  publishedOrdinaryCollatz_iff_cofinalCheckedSectionOutcomeBatches27 C hcheck

end AttackOnCollatz
