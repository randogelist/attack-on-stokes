import MasterPackage.FiniteLocalObstruction_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.AffineLocalDichotomy

open ChallengerDefinitions FiniteLocalObstruction

/-!
SOURCE ONLY — UNCOMPILED.
Inadmissibility has a bounded, permanent obstruction: one prime p kills
at least one form in every residue class. Positive slopes imply that all
simultaneously prime values must then occur at starts n <= p.
The obstruction prime can be bounded by the coefficient sum and the
number of forms. The converse cofinal-primality direction uses Dickson
and is not asserted unconditionally.
-/

theorem affine_eval_ge_start (L : AffineForm) (hL : 0 < L.slope)
    (n : ℕ) : n ≤ L.eval n := by
  have hm := Nat.mul_le_mul_right n (show 1 ≤ L.slope by omega)
  simp only [one_mul] at hm
  unfold AffineForm.eval
  exact hm.trans (Nat.le_add_right _ _)

/-- Reduction of the start to its residue preserves the value's residue. -/
theorem affine_eval_mod_start (L : AffineForm) (n p : ℕ) :
    L.eval (n % p) % p = L.eval n % p := by
  simp only [AffineForm.eval]
  calc
    _ = ((L.slope * (n % p)) % p + L.intercept % p) % p :=
      Nat.add_mod _ _ _
    _ = ((L.slope * n) % p + L.intercept % p) % p := by
      have h : (L.slope * (n % p)) % p = (L.slope * n) % p := by
        calc
          _ = (L.slope % p * ((n % p) % p)) % p := Nat.mul_mod _ _ _
          _ = (L.slope % p * (n % p)) % p := by rw [Nat.mod_mod]
          _ = _ := (Nat.mul_mod _ _ _).symm
      rw [h]
    _ = _ := (Nat.add_mod _ _ _).symm

def CoveringPrime (S : FiniteAffineSystem) (p : ℕ) : Prop :=
  p.Prime ∧ ∀ r : ℕ, r < p →
    ∃ L ∈ S.forms, L.eval r % p = 0

theorem COVERING_PRIME_IFF_NOT_ADMISSIBLE (S : FiniteAffineSystem) :
    (∃ p : ℕ, CoveringPrime S p) ↔ ¬ S.Admissible := by
  classical
  constructor
  · rintro ⟨p, hp, hcover⟩ ha
    obtain ⟨r, hr, hav⟩ := ha p hp
    obtain ⟨L, hL, hz⟩ := hcover r hr
    exact hav L hL hz
  · intro hn
    unfold FiniteAffineSystem.Admissible at hn
    push_neg at hn
    obtain ⟨p, hp, hcover⟩ := hn
    exact ⟨p, hp, hcover⟩

/-- A covering prime gives a literal finite upper bound on every prime hit. -/
theorem PRIME_PATTERN_LE_COVERING_PRIME
    (S : FiniteAffineSystem) (hS : S.PositiveSlopes)
    (p n : ℕ) (hcover : CoveringPrime S p) (hpat : S.PrimePatternAt n) :
    n ≤ p := by
  obtain ⟨L, hL, hz⟩ := hcover.2 (n % p) (Nat.mod_lt _ hcover.1.pos)
  have hz' : L.eval n % p = 0 :=
    (affine_eval_mod_start L n p).symm.trans hz
  have hd : p ∣ L.eval n := Nat.dvd_iff_mod_eq_zero.mpr hz'
  have hv := (hpat L hL).eq_one_or_self_of_dvd p hd
  have he : p = L.eval n := hv.resolve_left hcover.1.ne_one
  exact (affine_eval_ge_start L (hS L hL) n).trans (le_of_eq he.symm)

def obstructionBound (S : FiniteAffineSystem) : ℕ :=
  S.forms.card + ∑ L ∈ S.forms, L.slope

/-- Any inadmissible positive-slope system has a covering prime no larger
than the explicitly finite coefficient/cardinality bound. -/
theorem BOUNDED_COVERING_PRIME_OF_INADMISSIBLE
    (S : FiniteAffineSystem) (hS : S.PositiveSlopes)
    (hn : ¬ S.Admissible) :
    ∃ p : ℕ, p ≤ obstructionBound S ∧ CoveringPrime S p := by
  classical
  by_cases hPrim : PrimitiveForms S
  · have hSmall : ¬ SmallPrimeAdmissibility S := by
      intro hs
      exact hn ((ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_PRIMES S).mpr ⟨hPrim, hs⟩)
    unfold SmallPrimeAdmissibility at hSmall
    push_neg at hSmall
    obtain ⟨p, hp, hpc, hcover⟩ := hSmall
    refine ⟨p, ?_, hp, hcover⟩
    unfold obstructionBound
    exact hpc.trans (Nat.le_add_right _ _)
  · unfold PrimitiveForms at hPrim
    push_neg at hPrim
    obtain ⟨L, hL, hnc⟩ := hPrim
    obtain ⟨p, hp, ha, hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hpL := Nat.le_of_dvd (hS L hL) ha
    have hsum : L.slope ≤ ∑ K ∈ S.forms, K.slope :=
      Finset.single_le_sum (fun K _ => Nat.zero_le K.slope) hL
    refine ⟨p, ?_, hp, ?_⟩
    · unfold obstructionBound
      omega
    · intro r hr
      refine ⟨L, hL, Nat.dvd_iff_mod_eq_zero.mp ?_⟩
      unfold AffineForm.eval
      exact dvd_add (dvd_mul_of_dvd_left ha r) hb

theorem NO_PATTERN_ABOVE_OBSTRUCTION_BOUND
    (S : FiniteAffineSystem) (hS : S.PositiveSlopes)
    (hn : ¬ S.Admissible) (n : ℕ) (hlarge : obstructionBound S < n) :
    ¬ S.PrimePatternAt n := by
  intro hp
  obtain ⟨p, hpB, hcover⟩ := BOUNDED_COVERING_PRIME_OF_INADMISSIBLE S hS hn
  exact (not_le_of_gt hlarge)
    ((PRIME_PATTERN_LE_COVERING_PRIME S hS p n hcover hp).trans hpB)

/-- A single actual hit past the explicit obstruction bound certifies
global local admissibility, without any prime-distribution conjecture. -/
theorem ADMISSIBLE_OF_PATTERN_ABOVE_BOUND
    (S : FiniteAffineSystem) (hS : S.PositiveSlopes)
    (n : ℕ) (hlarge : obstructionBound S < n) (hp : S.PrimePatternAt n) :
    S.Admissible := by
  by_contra hn
  exact NO_PATTERN_ABOVE_OBSTRUCTION_BOUND S hS hn n hlarge hp

def CofinalPrimePatterns (S : FiniteAffineSystem) : Prop :=
  ∀ R : ℕ, ∃ n : ℕ, R ≤ n ∧ S.PrimePatternAt n

theorem ADMISSIBLE_OF_COFINAL_PATTERNS
    (S : FiniteAffineSystem) (hS : S.PositiveSlopes)
    (h : CofinalPrimePatterns S) : S.Admissible := by
  obtain ⟨n, hn, hp⟩ := h (obstructionBound S + 1)
  exact ADMISSIBLE_OF_PATTERN_ABOVE_BOUND S hS n (by omega) hp

/-- Dickson is exactly the missing direction in the local/global dichotomy. -/
theorem DICKSON_IFF_LOCAL_GLOBAL_PRIME_PATTERN_DICHOTOMY :
    FiniteAffineSystem.DicksonConjecture ↔
      ∀ S : FiniteAffineSystem, S.Nonempty → S.PositiveSlopes →
        (S.Admissible ↔ CofinalPrimePatterns S) := by
  constructor
  · intro h S hn hs
    exact ⟨fun ha => h S ⟨hn, hs, ha⟩,
      ADMISSIBLE_OF_COFINAL_PATTERNS S hs⟩
  · intro h S he
    exact (h S he.1 he.2.1).mp he.2.2

theorem DICKSON_IFF_SINGLE_PATTERN_ABOVE_EXPLICIT_BOUND :
    FiniteAffineSystem.DicksonConjecture ↔
      ∀ S : FiniteAffineSystem, S.Nonempty → S.PositiveSlopes →
        S.Admissible →
          ∀ R : ℕ, ∃ n : ℕ, max R (obstructionBound S + 1) ≤ n ∧
            S.PrimePatternAt n := by
  constructor
  · intro h S hn hs ha R
    exact h S ⟨hn, hs, ha⟩ _
  · intro h S he R
    obtain ⟨n, hn, hp⟩ := h S he.1 he.2.1 he.2.2 R
    exact ⟨n, (le_max_left _ _).trans hn, hp⟩

#print axioms BOUNDED_COVERING_PRIME_OF_INADMISSIBLE
#print axioms NO_PATTERN_ABOVE_OBSTRUCTION_BOUND
#print axioms ADMISSIBLE_OF_PATTERN_ABOVE_BOUND
#print axioms DICKSON_IFF_LOCAL_GLOBAL_PRIME_PATTERN_DICHOTOMY

end MasterPackage.AffineLocalDichotomy
