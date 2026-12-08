import MasterPackage.AffineProgressionThickening_uncompiled
import MasterPackage.AffineLocalDichotomy_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.MixedPrimeCompositePatterns

open ChallengerDefinitions AffineProgressionThickening AffineLocalDichotomy

/-!
SOURCE ONLY — UNCOMPILED.
Dickson already implies arbitrary finite mixed prime/nonprime patterns,
provided the desired forms are eligible, all forbidden forms have positive
slopes, and no forbidden form is proportional to a desired form.
One sufficiently large auxiliary prime can kill a forbidden form while
avoiding all desired forms. Restrict to that progression and repeat for
the remaining forbidden forms. No conjectural CRT or distribution axiom
is added. The positive-slope condition makes each forbidden value
eventually larger than its auxiliary divisor.
-/

/-- Cross-product separation from every desired form. -/
def SeparatedFrom (S : FiniteAffineSystem) (K : AffineForm) : Prop :=
  ∀ L ∈ S.forms, L.slope * K.intercept ≠ K.slope * L.intercept

theorem common_root_cross_mod
    (L K : AffineForm) (p r : ℕ) (hp : p.Prime)
    (hL : L.eval r % p = 0) (hK : K.eval r % p = 0) :
    (L.slope * K.intercept) % p = (K.slope * L.intercept) % p := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hLz : (L.slope : ZMod p) * (r : ZMod p) +
      (L.intercept : ZMod p) = 0 := by
    have hz := (ZMod.natCast_eq_zero_iff (L.eval r) p).mpr
      (Nat.dvd_iff_mod_eq_zero.mpr hL)
    simpa [AffineForm.eval, Nat.cast_add, Nat.cast_mul] using hz
  have hKz : (K.slope : ZMod p) * (r : ZMod p) +
      (K.intercept : ZMod p) = 0 := by
    have hz := (ZMod.natCast_eq_zero_iff (K.eval r) p).mpr
      (Nat.dvd_iff_mod_eq_zero.mpr hK)
    simpa [AffineForm.eval, Nat.cast_add, Nat.cast_mul] using hz
  apply (ZMod.natCast_eq_natCast_iff'
    (L.slope * K.intercept) (K.slope * L.intercept) p).mp
  push_cast
  calc
    _ = (L.slope : ZMod p) *
          ((K.slope : ZMod p) * (r : ZMod p) + (K.intercept : ZMod p)) -
          (K.slope : ZMod p) *
          ((L.slope : ZMod p) * (r : ZMod p) + (L.intercept : ZMod p)) +
          (K.slope : ZMod p) * (L.intercept : ZMod p) := by ring
    _ = _ := by rw [hKz, hLz]; ring

/-- A nonzero slope modulo a prime provides a root. -/
theorem root_of_positive_slope_below_prime
    (K : AffineForm) (p : ℕ) (hp : p.Prime)
    (hs : 0 < K.slope) (hsp : K.slope < p) :
    ∃ r : ℕ, r < p ∧ K.eval r % p = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have ha : (K.slope : ZMod p) ≠ 0 := by
    intro hz
    exact (not_le_of_gt hsp)
      (Nat.le_of_dvd hs ((ZMod.natCast_eq_zero_iff K.slope p).mp hz))
  let z : ZMod p := -(K.intercept : ZMod p) / (K.slope : ZMod p)
  refine ⟨z.val, ZMod.val_lt z, ?_⟩
  have hz : (K.eval z.val : ZMod p) = 0 := by
    simp only [AffineForm.eval, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_zmod_val]
    dsimp [z]
    field_simp [ha] <;> ring
  exact Nat.dvd_iff_mod_eq_zero.mp
    ((ZMod.natCast_eq_zero_iff (K.eval z.val) p).mp hz)

def separatorBound (S : FiniteAffineSystem) (K : AffineForm) : ℕ :=
  K.slope + ∑ L ∈ S.forms,
    (L.slope * K.intercept + K.slope * L.intercept)

/-- The auxiliary prime can be chosen above any prescribed lower bound. -/
theorem AUXILIARY_PRIME_SEPARATES_FORBIDDEN_FORM
    (S : FiniteAffineSystem) (K : AffineForm)
    (hs : 0 < K.slope) (hsep : SeparatedFrom S K) (B : ℕ) :
    ∃ p r : ℕ, B < p ∧ p.Prime ∧ r < p ∧
      K.eval r % p = 0 ∧ CompatibleProgression S p r := by
  classical
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes
    (max B (separatorBound S K) + 1)
  have hBound : separatorBound S K < p := by omega
  have hBp : B < p := by omega
  have hSlope : K.slope < p := by
    unfold separatorBound at hBound
    omega
  obtain ⟨r, hr, hz⟩ := root_of_positive_slope_below_prime K p hp hs hSlope
  refine ⟨p, r, hBp, hp, hr, hz, ?_⟩
  intro q hq hqd L hL
  have hqp : q = p := ((Nat.dvd_prime hp).mp hqd).resolve_left hq.ne_one
  subst q
  intro hLz
  have hsum : L.slope * K.intercept + K.slope * L.intercept ≤
      ∑ J ∈ S.forms, (J.slope * K.intercept + K.slope * J.intercept) :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hL
  unfold separatorBound at hBound
  have h₁ : L.slope * K.intercept < p := by omega
  have h₂ : K.slope * L.intercept < p := by omega
  have hcross := common_root_cross_mod L K p r hp hLz hz
  rw [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at hcross
  exact hsep L hL hcross

/-- Positive-step precomposition preserves nonproportionality. -/
theorem separated_progressionForm
    (S : FiniteAffineSystem) (K : AffineForm) (q r : ℕ)
    (hq : 0 < q) (h : SeparatedFrom S K) :
    SeparatedFrom (progressionSystem S q r) (progressionForm K q r) := by
  intro L' hL' he
  obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hL'
  apply h L hL
  have hcross :
      q * (L.slope * (K.slope * r) + L.slope * K.intercept) =
      q * (L.slope * (K.slope * r) + K.slope * L.intercept) := by
    calc
      _ = (progressionForm L q r).slope *
          (progressionForm K q r).intercept := by
            simp only [progressionForm]
            ring
      _ = (progressionForm K q r).slope *
          (progressionForm L q r).intercept := he
      _ = _ := by simp only [progressionForm]; ring
  exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hq hcross)

theorem divisor_persists_on_progression (K : AffineForm) (p r n : ℕ)
    (hz : K.eval r % p = 0) : p ∣ K.eval (p * n + r) := by
  have he : K.eval (p * n + r) = p * (K.slope * n) + K.eval r := by
    simp only [AffineForm.eval]
    ring
  rw [he]
  exact dvd_add (dvd_mul_right p _) (Nat.dvd_iff_mod_eq_zero.mpr hz)

theorem start_le_progression (p r n : ℕ) (hp : 0 < p) :
    n ≤ p*n+r := by
  have h := Nat.mul_le_mul_right n (show 1 ≤ p by omega)
  simp only [one_mul] at h
  exact h.trans (Nat.le_add_right _ _)

/-- General mixed prime/nonprime statement, with finitely many forbidden
positive-slope forms separated from all desired prime forms. -/
def MixedPatternLaw : Prop :=
  ∀ (S : FiniteAffineSystem), S.Eligible →
    ∀ F : List AffineForm,
      (∀ K ∈ F, 0 < K.slope) →
      (∀ K ∈ F, SeparatedFrom S K) →
      ∀ R : ℕ, ∃ n : ℕ, R ≤ n ∧ S.PrimePatternAt n ∧
        ∀ K ∈ F, ¬ (K.eval n).Prime

/-- The induction is on the number of forbidden forms. Each step fixes
one auxiliary prime divisor and transports the remaining problem to an
eligible positive-step progression. -/
theorem MIXED_PATTERN_LAW_OF_DICKSON
    (hD : FiniteAffineSystem.DicksonConjecture) : MixedPatternLaw := by
  have aux : ∀ k : ℕ, ∀ (S : FiniteAffineSystem) (F : List AffineForm),
      F.length = k → S.Eligible →
      (∀ K ∈ F, 0 < K.slope) →
      (∀ K ∈ F, SeparatedFrom S K) →
      ∀ R : ℕ, ∃ n : ℕ, R ≤ n ∧ S.PrimePatternAt n ∧
        ∀ K ∈ F, ¬ (K.eval n).Prime := by
    intro k
    induction k with
    | zero =>
      intro S F hlen he _ _
      intro R
      have hF : F = [] := List.length_eq_zero.mp hlen
      subst F
      obtain ⟨n, hn, hp⟩ := hD S he R
      exact ⟨n, hn, hp, by simp⟩
    | succ k ih =>
      intro S F hlen he hSlopes hSep R
      cases F with
      | nil => simp at hlen
      | cons K F =>
        have hLen : F.length = k := by simpa using hlen
        have hK : 0 < K.slope := hSlopes K (by simp)
        obtain ⟨p, r, _, hp, _, hz, hc⟩ :=
          AUXILIARY_PRIME_SEPARATES_FORBIDDEN_FORM S K hK
            (hSep K (by simp)) 0
        let S' := progressionSystem S p r
        let F' := F.map (fun L => progressionForm L p r)
        have he' : S'.Eligible := PROGRESSION_SYSTEM_ELIGIBLE S he p r hp.pos hc
        have hLen' : F'.length = k := by simpa [F'] using hLen
        have hSlopes' : ∀ L ∈ F', 0 < L.slope := by
          intro L hL
          obtain ⟨J, hJ, rfl⟩ := List.mem_map.mp hL
          exact Nat.mul_pos (hSlopes J (by simp [hJ])) hp.pos
        have hSep' : ∀ L ∈ F', SeparatedFrom S' L := by
          intro L hL
          obtain ⟨J, hJ, rfl⟩ := List.mem_map.mp hL
          exact separated_progressionForm S J p r hp.pos (hSep J (by simp [hJ]))
        obtain ⟨n, hn, hpat, hNo⟩ := ih S' F' hLen' he' hSlopes' hSep'
          (max R (p+1))
        let x := p*n+r
        have hnx : n ≤ x := start_le_progression p r n hp.pos
        refine ⟨x, (le_max_left _ _).trans (hn.trans hnx),
          (progression_pattern_iff S p r n).mp hpat, ?_⟩
        intro L hL
        rcases List.mem_cons.mp hL with heq | hmem
        · subst L
          have hpx : p < x := by
            have hh := (le_max_right R (p+1)).trans (hn.trans hnx)
            omega
          exact Nat.not_prime_of_dvd_of_lt
            (divisor_persists_on_progression K p r n hz) hp.two_le
            (hpx.trans_le (affine_eval_ge_start K hK x))
        · have hh := hNo (progressionForm L p r)
            (List.mem_map.mpr ⟨L, hmem, rfl⟩)
          simpa only [progressionForm_eval, x] using hh
  intro S he F hSlopes hSep R
  exact aux F.length S F rfl he hSlopes hSep R

theorem DICKSON_IFF_MIXED_PRIME_COMPOSITE_PATTERNS :
    FiniteAffineSystem.DicksonConjecture ↔ MixedPatternLaw := by
  constructor
  · exact MIXED_PATTERN_LAW_OF_DICKSON
  · intro h S he R
    obtain ⟨n, hn, hp, _⟩ := h S he [] (by simp) (by simp) R
    exact ⟨n, hn, hp⟩

#print axioms AUXILIARY_PRIME_SEPARATES_FORBIDDEN_FORM
#print axioms separated_progressionForm
#print axioms MIXED_PATTERN_LAW_OF_DICKSON
#print axioms DICKSON_IFF_MIXED_PRIME_COMPOSITE_PATTERNS

end MasterPackage.MixedPrimeCompositePatterns
