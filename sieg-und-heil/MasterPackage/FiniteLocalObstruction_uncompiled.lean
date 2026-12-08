import MasterPackage.AffinePrimitiveLocalArithmeticV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FiniteLocalObstruction

open ChallengerDefinitions
open AffinePrimitiveLocalArithmeticV34

attribute [local instance] Classical.propDecidable

/-!
SOURCE ONLY — UNCOMPILED.
For a finite affine system, global admissibility is equivalent to primitive
coefficients and testing primes at most the number of forms. The large-prime
argument is a finite injection: each primitive affine form kills at most one
residue. This is independent of singular-series convergence and RH.

The primitive-coefficient implication is now delegated to the already
native-work-checked Stage 1A theorem. The remaining source isolates primitive
root uniqueness, finite root-count control, and the finite obstruction
criterion itself.
-/

def PrimitiveForms (S : FiniteAffineSystem) : Prop :=
  ∀ L ∈ S.forms, Nat.Coprime L.slope L.intercept

def SmallPrimeAdmissibility (S : FiniteAffineSystem) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ S.forms.card →
    ∃ r : ℕ, r < p ∧ ∀ L ∈ S.forms, L.eval r % p ≠ 0

def FiniteEligibleCheck (S : FiniteAffineSystem) : Prop :=
  S.Nonempty ∧ S.PositiveSlopes ∧ PrimitiveForms S ∧
    SmallPrimeAdmissibility S

/-- The passed Stage 1A coefficient theorem supplies the primitive-form field. -/
theorem primitiveForms_of_admissible
    (S : FiniteAffineSystem) (h : S.Admissible) :
    PrimitiveForms S := by
  intro L hL
  exact affine_coefficients_coprime S h L hL

/-- No primitive affine form can have two distinct roots mod a prime. -/
theorem root_unique_of_primitive
    (L : AffineForm) (hL : Nat.Coprime L.slope L.intercept)
    (p r s : ℕ) (hp : p.Prime) (hr : r < p) (hs : s < p)
    (hr0 : L.eval r % p = 0) (hs0 : L.eval s % p = 0) :
    r = s := by
  have hndvd : ¬ p ∣ L.slope := by
    intro hdvd
    have hSlope : Nat.ModEq p L.slope 0 :=
      Nat.modEq_zero_iff_dvd.mpr hdvd
    have hConst : Nat.ModEq p (L.eval r) L.intercept := by
      simpa [AffineForm.eval] using
        (hSlope.mul_right r).add_right L.intercept
    change L.eval r % p = L.intercept % p at hConst
    have hb : p ∣ L.intercept :=
      Nat.dvd_iff_mod_eq_zero.mpr (hConst.symm.trans hr0)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hdvd, hb⟩) hL
  have he : Nat.ModEq p (L.eval r) (L.eval s) :=
    hr0.trans hs0.symm
  change Nat.ModEq p
    (L.slope * r + L.intercept)
    (L.slope * s + L.intercept) at he
  have hMul : Nat.ModEq p (L.slope * r) (L.slope * s) :=
    Nat.ModEq.add_right_cancel' L.intercept he
  have hCoprime : Nat.Coprime p L.slope :=
    hp.coprime_iff_not_dvd.mpr hndvd
  have hmod := Nat.ModEq.cancel_left_of_coprime hCoprime hMul
  change r % p = s % p at hmod
  rwa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at hmod

/-- Root-count control does not need the global admissibility premise. -/
theorem localRootCount_le_card_of_primitive
    (S : FiniteAffineSystem) (h : PrimitiveForms S)
    (p : ℕ) (hp : p.Prime) :
    S.localRootCount p ≤ S.forms.card := by
  classical
  let roots := (Finset.range p).filter
    (fun r => ∃ L ∈ S.forms, L.eval r % p = 0)
  have witness (r : ℕ) (hr : r ∈ roots) :
      ∃ L ∈ S.forms, L.eval r % p = 0 :=
    (Finset.mem_filter.mp hr).2
  let pick (r : ℕ) : AffineForm :=
    if hr : r ∈ roots then Classical.choose (witness r hr) else ⟨0, 0⟩
  have pick_spec (r : ℕ) (hr : r ∈ roots) :
      pick r ∈ S.forms ∧ (pick r).eval r % p = 0 := by
    unfold pick
    rw [dif_pos hr]
    exact Classical.choose_spec (witness r hr)
  unfold FiniteAffineSystem.localRootCount
  change roots.card ≤ S.forms.card
  apply Finset.card_le_card_of_injOn pick
  · intro r hr
    exact (pick_spec r hr).1
  · intro r hr s hs he
    have hr' := pick_spec r hr
    have hs' := pick_spec s hs
    rw [← he] at hs'
    exact root_unique_of_primitive (pick r) (h _ hr'.1) p r s hp
      (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hs).1) hr'.2 hs'.2

/-- Primitive forms cannot cover every residue once p exceeds their number. -/
theorem avoiding_residue_of_card_lt_prime
    (S : FiniteAffineSystem) (h : PrimitiveForms S)
    (p : ℕ) (hp : p.Prime) (hlarge : S.forms.card < p) :
    ∃ r : ℕ, r < p ∧ ∀ L ∈ S.forms, L.eval r % p ≠ 0 := by
  classical
  by_contra hn
  have hkilled :
      ∀ r : ℕ, r < p → ∃ L ∈ S.forms, L.eval r % p = 0 := by
    intro r hr
    by_contra hnone
    apply hn
    refine ⟨r, hr, ?_⟩
    intro L hL hzero
    exact hnone ⟨L, hL, hzero⟩
  have hsub : Finset.range p ⊆
      (Finset.range p).filter (fun r => ∃ L ∈ S.forms, L.eval r % p = 0) := by
    intro r hr
    exact Finset.mem_filter.mpr
      ⟨hr, hkilled r (Finset.mem_range.mp hr)⟩
  have hcard : p ≤ S.localRootCount p := by
    unfold FiniteAffineSystem.localRootCount
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hb := localRootCount_le_card_of_primitive S h p hp
  omega

/-- Exact finite local obstruction criterion for arbitrary finite systems. -/
theorem ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_PRIMES
    (S : FiniteAffineSystem) :
    S.Admissible ↔ PrimitiveForms S ∧ SmallPrimeAdmissibility S := by
  constructor
  · intro h
    exact ⟨primitiveForms_of_admissible S h, fun p hp _ => h p hp⟩
  · rintro ⟨hprim, hsmall⟩ p hp
    by_cases h : p ≤ S.forms.card
    · exact hsmall p hp h
    · exact avoiding_residue_of_card_lt_prime S hprim p hp (lt_of_not_ge h)

/-- Eligibility is equivalent to its completely finite local certificate. -/
theorem ELIGIBLE_IFF_FINITE_LOCAL_CHECK (S : FiniteAffineSystem) :
    S.Eligible ↔ FiniteEligibleCheck S := by
  constructor
  · rintro ⟨hn, hs, ha⟩
    obtain ⟨hp, hl⟩ :=
      (ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_PRIMES S).mp ha
    exact ⟨hn, hs, hp, hl⟩
  · rintro ⟨hn, hs, hp, hl⟩
    exact ⟨hn, hs,
      (ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_PRIMES S).mpr ⟨hp, hl⟩⟩

#print axioms MasterPackage.FiniteLocalObstruction.primitiveForms_of_admissible
#print axioms MasterPackage.FiniteLocalObstruction.root_unique_of_primitive
#print axioms MasterPackage.FiniteLocalObstruction.localRootCount_le_card_of_primitive
#print axioms MasterPackage.FiniteLocalObstruction.avoiding_residue_of_card_lt_prime
#print axioms MasterPackage.FiniteLocalObstruction.ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_PRIMES
#print axioms MasterPackage.FiniteLocalObstruction.ELIGIBLE_IFF_FINITE_LOCAL_CHECK

end MasterPackage.FiniteLocalObstruction
