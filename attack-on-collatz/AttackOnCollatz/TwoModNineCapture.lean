import AttackOnCollatz.TwoModNineSection
import AttackOnCollatz.SectionExcursion27

/-!
# Global decomposition through `20 mod 27`

Every positive shortcut orbit visits `2 mod 9`. Such a visit has residue `2`,
`11`, or `20 mod 27`. The first two residues lie in the certified modulo-27
interior; the excursion theorem says that they either reach `1` or enter
`20 mod 27`.

Therefore every positive input either reaches `1` or reaches `20 mod 27`.
Bad-orbit capture is an immediate corollary, and Collatz is reduced to
well-foundedness of the first-return relation alone.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- Reduction modulo `27` refines reduction modulo `9`. -/
theorem mod_nine_eq_mod_twentySeven_mod (n : ℕ) :
    n % 9 = (n % 27) % 9 := by
  omega

/-- A `2 mod 9` integer has one of the three expected residues modulo `27`. -/
theorem twoModNine_mod_twentySeven_cases {n : ℕ}
    (h : TwoModNine n) :
    n % 27 = 2 ∨ n % 27 = 11 ∨ n % 27 = 20 := by
  unfold TwoModNine at h
  rw [mod_nine_eq_mod_twentySeven_mod] at h
  have h27 : n % 27 < 27 := Nat.mod_lt n (by norm_num)
  interval_cases hres : n % 27 <;> norm_num [hres] at h ⊢

/-- Additive composition law for the root iterator. -/
theorem iterate_add_twoModNineCapture (a b n : ℕ) :
    iterate (a + b) n = iterate b (iterate a n) := by
  induction a generalizing n with
  | zero => simp [iterate]
  | succ a ih =>
      rw [Nat.succ_add]
      change iterate (a + b) (step n) = iterate b (iterate a (step n))
      exact ih (step n)

/-- Convergence of a forward tail implies convergence of the original root
input. -/
theorem reachesOne_of_tail_twoModNineCapture (n k : ℕ)
    (h : ReachesOne (iterate k n)) : ReachesOne n := by
  obtain ⟨j, hj⟩ := h
  refine ⟨k + j, ?_⟩
  rw [iterate_add_twoModNineCapture]
  exact hj

/-- Every positive input either reaches `1` or reaches the section
`20 mod 27`. -/
theorem reachesOne_or_hitsTwentyModTwentySeven
    (n : ℕ) (hn : 0 < n) :
    ReachesOne n ∨
      ∃ k : ℕ, TwentyModTwentySeven (iterate k n) := by
  obtain ⟨k, htwo⟩ := every_positive_hits_twoModNine n hn
  let x := iterate k n
  have hxTwo : TwoModNine x := by
    simpa [x] using htwo
  rcases twoModNine_mod_twentySeven_cases hxTwo with hx2 | hx11 | hx20
  · have hinterior : InteriorResidue27 (x % 27) := by
      simp [InteriorResidue27, hx2]
    rcases interior_reachesOne_or_returnsTwentyModTwentySeven x hinterior with
        hreach | hreturn
    · left
      exact reachesOne_of_tail_twoModNineCapture n k hreach
    · right
      obtain ⟨j, _hjpos, hj⟩ := hreturn
      refine ⟨k + j, ?_⟩
      rw [iterate_add_twoModNineCapture]
      simpa [x] using hj
  · have hinterior : InteriorResidue27 (x % 27) := by
      simp [InteriorResidue27, hx11]
    rcases interior_reachesOne_or_returnsTwentyModTwentySeven x hinterior with
        hreach | hreturn
    · left
      exact reachesOne_of_tail_twoModNineCapture n k hreach
    · right
      obtain ⟨j, _hjpos, hj⟩ := hreturn
      refine ⟨k + j, ?_⟩
      rw [iterate_add_twoModNineCapture]
      simpa [x] using hj
  · right
    exact ⟨k, by simpa [x, TwentyModTwentySeven] using hx20⟩

/-- Every hypothetical bad orbit reaches `20 mod 27`; no separate capture
premise is needed. -/
theorem badOrbitHitsTwentyModTwentySeven_unconditional :
    BadOrbitHitsTwentyModTwentySeven := by
  intro n hn hbad
  rcases reachesOne_or_hitsTwentyModTwentySeven n hn with hreach | hhit
  · exfalso
    exact hbad ((reachesOne_iff_frontier n).1 hreach)
  · obtain ⟨k, hk⟩ := hhit
    refine ⟨k, ?_⟩
    rw [← iterate_eq_frontier]
    exact hk

/-- Once the finite excursion and modulo-9 section modules are available,
Collatz is reduced to first-return well-foundedness alone. -/
theorem WELLFOUNDED_FIRST_RETURN_27_IMPLIES_COLLATZ_UNCONDITIONALLY
    (hWF : WellFounded FrontierSuper.FirstReturn27) :
    CollatzConjecture :=
  WELLFOUNDED_FIRST_RETURN_27_IMPLIES_COLLATZ
    badOrbitHitsTwentyModTwentySeven_unconditional hWF

end AttackOnCollatz
