import AttackOnCollatz.SectionExcursion27
import AttackOnCollatz.AffineDefectValuation

/-!
# Unconditional capture of bad orbits by `20 mod 27`

The shortcut residue graph modulo `9` admits a finite well-founded proof that
every positive orbit visits `2 mod 9`.  Such a visit has residue `2`, `11`, or
`20 mod 27`.  The first two residues lie in the certified modulo-27 interior;
the excursion theorem says that they either reach `1` or enter `20 mod 27`.
A bad orbit cannot take the first alternative.

Thus the previously explicit bad-orbit capture premise is derivable from the
finite residue/valuation modules.  Collatz is then reduced to well-foundedness
of the first-return relation alone.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- The universally hit section modulo `9`. -/
def TwoModNine (n : ℕ) : Prop :=
  n % 9 = 2

/-- One shortcut residue transition modulo `9`. -/
def residueStep9 (r parity : ℕ) : ℕ :=
  if parity = 0 then (5 * r) % 9 else (5 * (3 * r + 1)) % 9

/-- Division by two modulo `9`, using the inverse `5`. -/
theorem half_mod_nine_of_two_mul_eq {q x : ℕ}
    (h : 2 * q = x) :
    q % 9 = (5 * (x % 9)) % 9 := by
  calc
    q % 9 = (10 * q) % 9 := by
      rw [show 10 * q = 9 * q + q by omega]
      simp
    _ = (5 * x) % 9 := by
      congr 1
      omega
    _ = (5 * (x % 9)) % 9 := by
      simp [Nat.mul_mod]

/-- Exact shortcut residue transition modulo `9`. -/
theorem step_mod_nine (n : ℕ) :
    step n % 9 = residueStep9 (n % 9) (n % 2) := by
  unfold step residueStep9
  by_cases he : n % 2 = 0
  · simp only [he, if_pos]
    exact half_mod_nine_of_two_mul_eq (by omega)
  · have ho : n % 2 = 1 := by omega
    simp only [he, if_false]
    have hhalf := half_mod_nine_of_two_mul_eq
      (q := (3 * n + 1) / 2) (x := 3 * n + 1) (by omega)
    calc
      (3 * n + 1) / 2 % 9 = (5 * ((3 * n + 1) % 9)) % 9 := hhalf
      _ = (5 * (3 * (n % 9) + 1)) % 9 := by
        simp [Nat.mul_mod, Nat.add_mod]

/-- High same-phase component in the modulo-9 graph. -/
def HighResidue9 (r : ℕ) : Prop :=
  r % 9 = 0 ∨ r % 9 = 3 ∨ r % 9 = 6

/-- Coarse phase rank for avoiding `2 mod 9`. -/
def residuePhase9 (r : ℕ) : ℕ :=
  match r % 9 with
  | 0 | 1 | 3 | 6 => 4
  | 5 => 3
  | 7 => 2
  | 8 => 1
  | 4 => 0
  | _ => 0

/-- Fine measure inside equal-phase modulo-9 transitions. -/
def residueDepth9 (n : ℕ) : ℕ := by
  classical
  exact
    if HighResidue9 (n % 9) then n
    else if n % 9 = 8 then padicValNat 2 (n + 1)
    else 0

/-- Complete finite classification of every transition avoiding state `2`. -/
theorem residueStep9_phase_classification
    (r parity : ℕ) (_hr : r < 9) (_hp : parity < 2)
    (hsource : r ≠ 2)
    (hnotTarget : residueStep9 r parity ≠ 2) :
    residuePhase9 (residueStep9 r parity) < residuePhase9 r ∨
      (HighResidue9 r ∧ HighResidue9 (residueStep9 r parity) ∧ parity = 0) ∨
      (r = 8 ∧ parity = 1 ∧ residueStep9 r parity = 8) := by
  interval_cases r <;> interval_cases parity
  all_goals
    try norm_num [HighResidue9, residuePhase9, residueStep9] at hsource
  all_goals
    try norm_num [HighResidue9, residuePhase9, residueStep9] at hnotTarget
  all_goals
    norm_num [HighResidue9, residuePhase9, residueStep9]

/-- One odd shortcut self-loop at residue `8 mod 9` consumes one unit of the
`v₂(n+1)` budget. -/
theorem padicValNat_two_step_add_one_lt_of_odd9 {n : ℕ}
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

/-- Any positive non-target step strictly decreases the modulo-9 phase/depth
measure. -/
theorem residueMeasure9_step_lt {n : ℕ}
    (hn : 0 < n) (hsource : n % 9 ≠ 2)
    (htarget : step n % 9 ≠ 2) :
    Prod.Lex (fun a b : ℕ => a < b) (fun a b : ℕ => a < b)
      (residuePhase9 (step n % 9), residueDepth9 (step n))
      (residuePhase9 (n % 9), residueDepth9 n) := by
  have hr : n % 9 < 9 := Nat.mod_lt n (by norm_num)
  have hp : n % 2 < 2 := Nat.mod_lt n (by norm_num)
  have hclass := residueStep9_phase_classification
    (n % 9) (n % 2) hr hp hsource
  rw [← step_mod_nine] at hclass
  rcases hclass htarget with hphase | hhigh | hloop
  · apply Prod.lex_def.mpr
    exact Or.inl hphase
  · rcases hhigh with ⟨hsourceHigh, htargetHigh, heven⟩
    apply Prod.lex_def.mpr
    right
    constructor
    · unfold HighResidue9 at hsourceHigh htargetHigh
      rcases hsourceHigh with h | h | h <;>
        rcases htargetHigh with ht | ht | ht <;>
        simp [residuePhase9, h, ht]
    · simp only [residueDepth9]
      rw [if_pos htargetHigh, if_pos hsourceHigh]
      unfold step
      simp [heven]
      omega
  · rcases hloop with ⟨hsource8, hodd, htarget8⟩
    have hsourceNotHigh : ¬ HighResidue9 (n % 9) := by
      rw [hsource8]
      norm_num [HighResidue9]
    have htargetNotHigh : ¬ HighResidue9 (step n % 9) := by
      rw [htarget8]
      norm_num [HighResidue9]
    apply Prod.lex_def.mpr
    right
    constructor
    · simp [residuePhase9, hsource8, htarget8]
    · simp only [residueDepth9]
      rw [if_neg htargetNotHigh, if_pos htarget8,
        if_neg hsourceNotHigh, if_pos hsource8]
      exact padicValNat_two_step_add_one_lt_of_odd9 hodd

/-- One shortcut step while both endpoints avoid `2 mod 9`. -/
def AvoidTwoStep9 (m n : ℕ) : Prop :=
  0 < n ∧ n % 9 ≠ 2 ∧ m % 9 ≠ 2 ∧ m = step n

/-- The avoiding-step relation is well-founded. -/
theorem wellFoundedAvoidTwoStep9 : WellFounded AvoidTwoStep9 := by
  have hlex : WellFounded
      (Prod.Lex (fun a b : ℕ => a < b) (fun a b : ℕ => a < b)) :=
    wellFounded_lt.prod_lex wellFounded_lt
  have hpull : WellFounded
      (fun m n : ℕ =>
        Prod.Lex (fun a b : ℕ => a < b) (fun a b : ℕ => a < b)
          (residuePhase9 (m % 9), residueDepth9 m)
          (residuePhase9 (n % 9), residueDepth9 n)) :=
    WellFounded.onFun hlex
  exact hpull.mono (fun m n hstep => by
    rcases hstep with ⟨hn, hsource, htarget, rfl⟩
    exact residueMeasure9_step_lt hn hsource htarget)

/-- Every positive shortcut orbit visits `2 mod 9`. -/
theorem every_positive_hits_twoModNine :
    ∀ n : ℕ, 0 < n → ∃ k : ℕ, TwoModNine (iterate k n) := by
  intro n
  let P : ℕ → Prop := fun x =>
    0 < x → ∃ k : ℕ, TwoModNine (iterate k x)
  change P n
  refine WellFounded.induction wellFoundedAvoidTwoStep9 n ?_
  intro n ih
  change 0 < n → ∃ k : ℕ, TwoModNine (iterate k n)
  intro hn
  by_cases hsource : n % 9 = 2
  · exact ⟨0, hsource⟩
  have hstepPos : 0 < step n := by
    unfold step
    split <;> omega
  by_cases htarget : step n % 9 = 2
  · refine ⟨1, ?_⟩
    simpa [TwoModNine, iterate] using htarget
  have htail := ih (step n)
    ⟨hn, hsource, htarget, rfl⟩ hstepPos
  obtain ⟨k, hk⟩ := htail
  refine ⟨k + 1, ?_⟩
  simpa [TwoModNine, iterate] using hk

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
  interval_cases hres : n % 27
  all_goals
    try norm_num [hres] at h
  all_goals
    norm_num [hres]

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

/-- Every hypothetical bad orbit reaches `20 mod 27`; no separate capture
premise is needed. -/
theorem badOrbitHitsTwentyModTwentySeven_unconditional :
    BadOrbitHitsTwentyModTwentySeven := by
  intro n hn hbad
  obtain ⟨k, htwo⟩ := every_positive_hits_twoModNine n hn
  let x := iterate k n
  have hxTwo : TwoModNine x := by
    simpa [x] using htwo
  rcases twoModNine_mod_twentySeven_cases hxTwo with hx2 | hx11 | hx20
  · have hinterior : InteriorResidue27 (x % 27) := by
      simp [InteriorResidue27, hx2]
    rcases interior_reachesOne_or_returnsTwentyModTwentySeven x hinterior with
        hreach | hreturn
    · exfalso
      apply hbad
      apply (reachesOne_iff_frontier n).1
      exact reachesOne_of_tail_twoModNineCapture n k hreach
    · obtain ⟨j, hjpos, hj⟩ := hreturn
      refine ⟨k + j, ?_⟩
      rw [← iterate_eq_frontier]
      rw [iterate_add_twoModNineCapture]
      simpa [x] using hj
  · have hinterior : InteriorResidue27 (x % 27) := by
      simp [InteriorResidue27, hx11]
    rcases interior_reachesOne_or_returnsTwentyModTwentySeven x hinterior with
        hreach | hreturn
    · exfalso
      apply hbad
      apply (reachesOne_iff_frontier n).1
      exact reachesOne_of_tail_twoModNineCapture n k hreach
    · obtain ⟨j, hjpos, hj⟩ := hreturn
      refine ⟨k + j, ?_⟩
      rw [← iterate_eq_frontier]
      rw [iterate_add_twoModNineCapture]
      simpa [x] using hj
  · refine ⟨k, ?_⟩
    rw [← iterate_eq_frontier]
    unfold FrontierSuper.TwentyModTwentySeven
    simpa [x] using hx20

/-- Once the finite excursion and modulo-9 capture modules are available,
Collatz is reduced to first-return well-foundedness alone. -/
theorem WELLFOUNDED_FIRST_RETURN_27_IMPLIES_COLLATZ_UNCONDITIONALLY
    (hWF : WellFounded FrontierSuper.FirstReturn27) :
    CollatzConjecture :=
  WELLFOUNDED_FIRST_RETURN_27_IMPLIES_COLLATZ
    badOrbitHitsTwentyModTwentySeven_unconditional hWF

end AttackOnCollatz
