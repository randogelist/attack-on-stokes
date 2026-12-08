import MasterPackage.FiniteLocalObstruction_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffineProgressionThickening

open ChallengerDefinitions FiniteLocalObstruction

/-!
SOURCE ONLY — UNCOMPILED.
Two distinct Dickson transport edges:
* precomposition by any locally compatible positive-step progression;
* repetition of any eligible system in finitely many equally spaced blocks.
For k blocks it is enough that d is a multiple of (k * card S.forms)!.
No analytic correlation, singular-series limit, or prime conjecture is
assumed in the eligibility lemmas. Dickson remains the explicit premise
of the existence conclusions.
-/

def progressionForm (L : AffineForm) (q r : ℕ) : AffineForm :=
  ⟨L.slope * q, L.slope * r + L.intercept⟩

theorem progressionForm_eval (L : AffineForm) (q r n : ℕ) :
    (progressionForm L q r).eval n = L.eval (q * n + r) := by
  simp only [progressionForm, AffineForm.eval]
  ring

def progressionSystem (S : FiniteAffineSystem) (q r : ℕ) :
    FiniteAffineSystem where
  forms := S.forms.image (fun L => progressionForm L q r)

/-- Only primes dividing the progression step require a new local check. -/
def CompatibleProgression (S : FiniteAffineSystem) (q r : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ q →
    ∀ L ∈ S.forms, L.eval r % p ≠ 0

theorem PROGRESSION_SYSTEM_ELIGIBLE
    (S : FiniteAffineSystem) (hS : S.Eligible) (q r : ℕ)
    (hq : 0 < q) (hCompat : CompatibleProgression S q r) :
    (progressionSystem S q r).Eligible := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨L, hL⟩ := hS.1
    exact ⟨progressionForm L q r, Finset.mem_image.mpr ⟨L, hL, rfl⟩⟩
  · intro K hK
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hK
    exact Nat.mul_pos (hS.2.1 L hL) hq
  · intro p hp
    by_cases hd : p ∣ q
    · refine ⟨0, hp.pos, ?_⟩
      intro K hK
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hK
      rw [progressionForm_eval, mul_zero, zero_add]
      exact hCompat p hp hd L hL
    · obtain ⟨a, _, hAvoid⟩ := hS.2.2 p hp
      letI : Fact p.Prime := ⟨hp⟩
      letI : NeZero p := ⟨hp.ne_zero⟩
      have hqz : (q : ZMod p) ≠ 0 := by
        intro hz
        exact hd ((ZMod.natCast_eq_zero_iff q p).mp hz)
      let z : ZMod p := ((a : ZMod p) - (r : ZMod p)) / (q : ZMod p)
      have harg : ((q * z.val + r : ℕ) : ZMod p) = (a : ZMod p) := by
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
        dsimp [z]
        field_simp [hqz] <;> ring
      refine ⟨z.val, ZMod.val_lt z, ?_⟩
      intro K hK
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hK
      rw [progressionForm_eval]
      intro hzero
      have hcast : ((L.eval (q * z.val + r) : ℕ) : ZMod p) =
          (L.eval a : ZMod p) := by
        simp only [AffineForm.eval, Nat.cast_add, Nat.cast_mul] at harg ⊢
        rw [harg]
      have hz : ((L.eval (q * z.val + r) : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_iff_mod_eq_zero.mpr hzero)
      rw [hcast] at hz
      exact hAvoid L hL
        (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ p).mp hz))

theorem progression_pattern_iff
    (S : FiniteAffineSystem) (q r n : ℕ) :
    (progressionSystem S q r).PrimePatternAt n ↔
      S.PrimePatternAt (q * n + r) := by
  constructor
  · intro h L hL
    have hp := h (progressionForm L q r) (Finset.mem_image.mpr ⟨L, hL, rfl⟩)
    rwa [progressionForm_eval] at hp
  · intro h K hK
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hK
    rw [progressionForm_eval]
    exact h L hL

def DicksonInCompatibleProgressions : Prop :=
  ∀ S : FiniteAffineSystem, S.Eligible → ∀ q r : ℕ,
    0 < q → CompatibleProgression S q r →
    ∀ R : ℕ, ∃ n : ℕ, R ≤ n ∧ S.PrimePatternAt (q * n + r)

theorem DICKSON_IFF_COMPATIBLE_PROGRESSIONS :
    FiniteAffineSystem.DicksonConjecture ↔ DicksonInCompatibleProgressions := by
  constructor
  · intro h S he q r hq hc R
    obtain ⟨n, hn, hp⟩ :=
      h (progressionSystem S q r) (PROGRESSION_SYSTEM_ELIGIBLE S he q r hq hc) R
    exact ⟨n, hn, (progression_pattern_iff S q r n).mp hp⟩
  · intro h S he R
    have hc : CompatibleProgression S 1 0 := by
      intro p hp hd L hL
      have hle := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hd
      have h2 := hp.two_le
      omega
    obtain ⟨n, hn, hp⟩ := h S he 1 0 (by decide) hc R
    exact ⟨n, hn, by simpa using hp⟩

/-- Translation of one form keeps its slope and adds a slope multiple
to its intercept. -/
def translateForm (L : AffineForm) (t : ℕ) : AffineForm :=
  ⟨L.slope, L.slope * t + L.intercept⟩

theorem translateForm_eval (L : AffineForm) (t n : ℕ) :
    (translateForm L t).eval n = L.eval (n + t) := by
  simp only [translateForm, AffineForm.eval]
  ring

theorem primitive_translateForm (L : AffineForm) (t : ℕ)
    (h : Nat.Coprime L.slope L.intercept) :
    Nat.Coprime (translateForm L t).slope (translateForm L t).intercept := by
  by_contra hn
  obtain ⟨p, hp, ha, hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  change p ∣ L.slope at ha
  change p ∣ L.slope * t + L.intercept at hb
  have hz := Nat.dvd_iff_mod_eq_zero.mp hb
  rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left ha t),
    zero_add, Nat.mod_mod] at hz
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p, hp, ha, Nat.dvd_iff_mod_eq_zero.mpr hz⟩) h

/-- The union of the k translates S(n+j*d), with duplicate forms removed. -/
def repeatedSystem (S : FiniteAffineSystem) (d k : ℕ) :
    FiniteAffineSystem where
  forms := (S.forms.product (Finset.range k)).image
    (fun Lj => translateForm Lj.1 (Lj.2 * d))

theorem repeatedSystem_card_le (S : FiniteAffineSystem) (d k : ℕ) :
    (repeatedSystem S d k).forms.card ≤ S.forms.card * k := by
  unfold repeatedSystem
  calc
    _ ≤ (S.forms.product (Finset.range k)).card := Finset.card_image_le
    _ = _ := by rw [Finset.card_product, Finset.card_range]

/-- Every small prime is absorbed by the factorial spacing; every larger
prime is handled by the finite primitive-form root count. -/
theorem REPEATED_SYSTEM_ELIGIBLE
    (S : FiniteAffineSystem) (he : S.Eligible) (d k : ℕ)
    (hk : 0 < k) (hSpacing : (S.forms.card * k).factorial ∣ d) :
    (repeatedSystem S d k).Eligible := by
  classical
  apply (ELIGIBLE_IFF_FINITE_LOCAL_CHECK (repeatedSystem S d k)).mpr
  have hprim := primitiveForms_of_admissible S he.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨L, hL⟩ := he.1
    exact ⟨translateForm L (0 * d), Finset.mem_image.mpr
      ⟨(L, 0), Finset.mem_product.mpr ⟨hL, Finset.mem_range.mpr hk⟩, rfl⟩⟩
  · intro K hK
    obtain ⟨⟨L,j⟩, hLj, rfl⟩ := Finset.mem_image.mp hK
    exact he.2.1 L (Finset.mem_product.mp hLj).1
  · intro K hK
    obtain ⟨⟨L,j⟩, hLj, rfl⟩ := Finset.mem_image.mp hK
    exact primitive_translateForm L (j * d) (hprim L (Finset.mem_product.mp hLj).1)
  · intro p hp hsmall
    have hpbound : p ≤ S.forms.card * k :=
      hsmall.trans (repeatedSystem_card_le S d k)
    have hpd : p ∣ d := (Nat.dvd_factorial hp.pos hpbound).trans hSpacing
    obtain ⟨r, hr, hAvoid⟩ := he.2.2 p hp
    refine ⟨r, hr, ?_⟩
    intro K hK
    obtain ⟨⟨L,j⟩, hLj, rfl⟩ := Finset.mem_image.mp hK
    have hL := (Finset.mem_product.mp hLj).1
    have hdiv : p ∣ L.slope * (j * d) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpd j) L.slope
    rw [translateForm_eval]
    have heq : L.eval (r + j * d) = L.eval r + L.slope * (j * d) := by
      simp only [AffineForm.eval]
      ring
    rw [heq, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdiv, add_zero, Nat.mod_mod]
    exact hAvoid L hL

theorem repeated_pattern_iff (S : FiniteAffineSystem) (d k n : ℕ) :
    (repeatedSystem S d k).PrimePatternAt n ↔
      ∀ j : ℕ, j < k → S.PrimePatternAt (n + j * d) := by
  constructor
  · intro h j hj L hL
    have hp := h (translateForm L (j * d)) (Finset.mem_image.mpr
      ⟨(L,j), Finset.mem_product.mpr ⟨hL, Finset.mem_range.mpr hj⟩, rfl⟩)
    rwa [translateForm_eval] at hp
  · intro h K hK
    obtain ⟨⟨L,j⟩, hLj, rfl⟩ := Finset.mem_image.mp hK
    rw [translateForm_eval]
    exact h j (Finset.mem_range.mp (Finset.mem_product.mp hLj).2)
      L (Finset.mem_product.mp hLj).1

def DicksonRepeatedBlocks : Prop :=
  ∀ S : FiniteAffineSystem, S.Eligible → ∀ d k : ℕ,
    0 < d → 0 < k → (S.forms.card * k).factorial ∣ d →
    ∀ R : ℕ, ∃ n : ℕ, R ≤ n ∧
      ∀ j : ℕ, j < k → S.PrimePatternAt (n + j * d)

/-- Dickson is equivalent to cofinally repeated prime constellations,
with every admissibility-safe positive factorial-multiple spacing. -/
theorem DICKSON_IFF_REPEATED_PRIME_BLOCKS :
    FiniteAffineSystem.DicksonConjecture ↔ DicksonRepeatedBlocks := by
  constructor
  · intro h S he d k _hd hk hSpacing R
    obtain ⟨n, hn, hp⟩ :=
      h (repeatedSystem S d k) (REPEATED_SYSTEM_ELIGIBLE S he d k hk hSpacing) R
    exact ⟨n, hn, (repeated_pattern_iff S d k n).mp hp⟩
  · intro h S he R
    let d := (S.forms.card * 1).factorial
    have hd : 0 < d := Nat.factorial_pos _
    obtain ⟨n, hn, hp⟩ := h S he d 1 hd (by decide) (dvd_refl _) R
    exact ⟨n, hn, by simpa using hp 0 (by decide)⟩

/-- Canonical positive spacing: no additional arithmetic choice is needed. -/
theorem DICKSON_TO_FACTORIAL_SPACED_BLOCKS
    (h : FiniteAffineSystem.DicksonConjecture)
    (S : FiniteAffineSystem) (he : S.Eligible) (k R : ℕ) (hk : 0 < k) :
    ∃ n : ℕ, R ≤ n ∧ ∀ j : ℕ, j < k →
      S.PrimePatternAt (n + j * (S.forms.card * k).factorial) :=
  (DICKSON_IFF_REPEATED_PRIME_BLOCKS.mp h) S he
    (S.forms.card * k).factorial k (Nat.factorial_pos _) hk (dvd_refl _) R

#print axioms PROGRESSION_SYSTEM_ELIGIBLE
#print axioms DICKSON_IFF_COMPATIBLE_PROGRESSIONS
#print axioms REPEATED_SYSTEM_ELIGIBLE
#print axioms DICKSON_IFF_REPEATED_PRIME_BLOCKS
#print axioms DICKSON_TO_FACTORIAL_SPACED_BLOCKS

end MasterPackage.AffineProgressionThickening
