import AttackOnCollatz.ResiduePhase27
import AttackOnCollatz.AffineDefectValuation
import FrontierSuper.LexReturnMeasure27

/-!
# Well-founded excursions from the section `20 mod 27`

The finite phase decomposition has two equal-phase regions:

* the large recurrent core, where `largeCoreWeight27 r * n` decreases;
* the residue-26 odd self-loop, where `v₂(n+1)` decreases.

Combining these as a phase/depth lexicographic measure proves that no positive
orbit can remain forever in the nonterminal modulo-27 interior. Consequently,
every input in the section either reaches `1` or makes a finite positive return
to the section.

This theorem concerns one excursion. It does not by itself prove
well-foundedness of the repeated first-return relation.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- Fine measure inside a fixed modulo-27 phase. -/
def excursionDepth27 (n : ℕ) : ℕ := by
  classical
  exact
    if LargeCoreResidue27 (n % 27) then
      largeCoreWeight27 (n % 27) * n
    else if n % 27 = 26 then
      padicValNat 2 (n + 1)
    else
      0

/-- Phase/depth measure for nonterminal section excursions. -/
def excursionMeasure27 (n : ℕ) : ℕ × ℕ :=
  (residuePhase27 (n % 27), excursionDepth27 n)

/-- One step that remains inside the nonterminal residue graph. -/
def InteriorStep27 (m n : ℕ) : Prop :=
  1 < n ∧
  InteriorResidue27 (n % 27) ∧
  InteriorResidue27 (m % 27) ∧
  m = step n

/-- Interior residues cannot contain zero. -/
theorem pos_of_interiorResidue27 {n : ℕ}
    (h : InteriorResidue27 (n % 27)) : 0 < n := by
  unfold InteriorResidue27 at h
  omega

/-- Every residue in the large core has phase two. -/
theorem residuePhase27_eq_two_of_large {r : ℕ}
    (h : LargeCoreResidue27 r) : residuePhase27 r = 2 := by
  unfold LargeCoreResidue27 at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp [residuePhase27, h]

/-- One odd shortcut step strictly decreases `v₂(n+1)`. -/
theorem padicValNat_two_step_add_one_lt_of_odd {n : ℕ}
    (hodd : n % 2 = 1) :
    padicValNat 2 (step n + 1) < padicValNat 2 (n + 1) := by
  have htransport : 2 ^ 1 * (step n + 1) = 3 * (n + 1) := by
    have hstep := two_mul_step_odd n hodd
    norm_num
    omega
  exact padicValNat_two_lt_of_dyadic_transport
    (k := 1) (A := 3)
    (by norm_num) (by norm_num)
    (by omega) (by omega) htransport

/-- Every nonreturn interior shortcut step strictly decreases the
phase/depth measure. -/
theorem excursionMeasure27_step_lt {n : ℕ}
    (hn : 1 < n)
    (hsource : InteriorResidue27 (n % 27))
    (htarget : InteriorResidue27 (step n % 27)) :
    Prod.Lex (fun a b : ℕ => a < b) (fun a b : ℕ => a < b)
      (excursionMeasure27 (step n)) (excursionMeasure27 n) := by
  have hnotReturn : step n % 27 ≠ 20 := by
    intro hreturn
    unfold InteriorResidue27 at htarget
    omega
  rcases step_phase_classification hsource hnotReturn with
      hphase | hcore | hloop
  · apply Prod.lex_def.mpr
    exact Or.inl hphase
  · apply Prod.lex_def.mpr
    right
    constructor
    · simp only [excursionMeasure27]
      rw [residuePhase27_eq_two_of_large hcore.1,
        residuePhase27_eq_two_of_large hcore.2]
    · simp only [excursionMeasure27, excursionDepth27]
      rw [if_pos hcore.2, if_pos hcore.1]
      exact largeCoreWeight27_step_descent hn hcore.1 hcore.2
  · rcases hloop with ⟨hsource26, hodd, htarget26⟩
    have hsourceNotLarge : ¬ LargeCoreResidue27 (n % 27) := by
      rw [hsource26]
      norm_num [LargeCoreResidue27]
    have htargetNotLarge : ¬ LargeCoreResidue27 (step n % 27) := by
      rw [htarget26]
      norm_num [LargeCoreResidue27]
    apply Prod.lex_def.mpr
    right
    constructor
    · simp [excursionMeasure27, residuePhase27, hsource26, htarget26]
    · simp only [excursionMeasure27, excursionDepth27]
      rw [if_neg htargetNotLarge, if_pos htarget26,
        if_neg hsourceNotLarge, if_pos hsource26]
      exact padicValNat_two_step_add_one_lt_of_odd hodd

/-- The nonterminal excursion-step relation is well-founded. -/
theorem wellFoundedInteriorStep27 : WellFounded InteriorStep27 := by
  have hlex : WellFounded
      (Prod.Lex (fun a b : ℕ => a < b) (fun a b : ℕ => a < b)) :=
    wellFounded_lt.prod_lex wellFounded_lt
  have hpull : WellFounded
      (fun m n : ℕ =>
        Prod.Lex (fun a b : ℕ => a < b) (fun a b : ℕ => a < b)
          (excursionMeasure27 m) (excursionMeasure27 n)) :=
    WellFounded.onFun hlex
  exact hpull.mono (fun m n hstep => by
    rcases hstep with ⟨hn, hsource, htarget, rfl⟩
    exact excursionMeasure27_step_lt hn hsource htarget)

/-- The orbit makes a positive return to the selected section. -/
def ReturnsToTwentyModTwentySeven (n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ TwentyModTwentySeven (iterate k n)

/-- Every nonterminal interior input either reaches `1` or returns to the
section. -/
theorem interior_reachesOne_or_returnsTwentyModTwentySeven :
    ∀ n : ℕ, InteriorResidue27 (n % 27) →
      ReachesOne n ∨ ReturnsToTwentyModTwentySeven n := by
  intro n
  let P : ℕ → Prop := fun x =>
    InteriorResidue27 (x % 27) →
      ReachesOne x ∨ ReturnsToTwentyModTwentySeven x
  change P n
  refine WellFounded.induction wellFoundedInteriorStep27 n ?_
  intro n ih
  change InteriorResidue27 (n % 27) →
    ReachesOne n ∨ ReturnsToTwentyModTwentySeven n
  intro hsource
  by_cases hone : n = 1
  · left
    subst n
    exact ⟨0, rfl⟩
  have hn : 1 < n := by
    have hpos := pos_of_interiorResidue27 hsource
    omega
  rcases step_interior_or_return hsource with htarget | hreturn
  · have htail := ih (step n)
      ⟨hn, hsource, htarget, rfl⟩ htarget
    rcases htail with hreach | hret
    · left
      obtain ⟨k, hk⟩ := hreach
      refine ⟨k + 1, ?_⟩
      simpa [iterate] using hk
    · right
      obtain ⟨k, hkpos, hk⟩ := hret
      refine ⟨k + 1, by omega, ?_⟩
      simpa [iterate] using hk
  · right
    refine ⟨1, by omega, ?_⟩
    change step n % 27 = 20
    exact hreturn

/-- Every point of `20 mod 27` either reaches `1` or makes a finite positive
return to `20 mod 27`. -/
theorem twentyModTwentySeven_reachesOne_or_returns {n : ℕ}
    (hsection : TwentyModTwentySeven n) :
    ReachesOne n ∨ ReturnsToTwentyModTwentySeven n := by
  have hinterior : InteriorResidue27 (step n % 27) :=
    step_of_twentyModTwentySeven_interior hsection
  have htail := interior_reachesOne_or_returnsTwentyModTwentySeven
    (step n) hinterior
  rcases htail with hreach | hret
  · left
    obtain ⟨k, hk⟩ := hreach
    refine ⟨k + 1, ?_⟩
    simpa [iterate] using hk
  · right
    obtain ⟨k, hkpos, hk⟩ := hret
    refine ⟨k + 1, by omega, ?_⟩
    simpa [iterate] using hk

end AttackOnCollatz
