import MasterPackage.AffineSingularSeriesPositivityV33

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffineSingularSeriesLocalArithmeticV34

open ChallengerDefinitions
open AffinePrimePowerNativeBoundV32
open AffineSingularSeriesPositivityV33

attribute [local instance] Classical.propDecidable

/-!
# V34 local affine arithmetic stage — UNCOMPILED

This module isolates the finite local part of the V34 singular-series argument:

* admissibility forces primitive coefficients;
* distinct primitive positive-slope forms have distinct rational ratios;
* sufficiently large primes see one root per form and no collisions;
* hence the local root count equals the number of forms outside a finite head.

It is deliberately separated from the infinite-product convergence layer so a
future native cycle can diagnose the first arithmetic identities without also
building the summability and public-frontier modules.

No local Lean execution or native work-pass is claimed.
-/

/-- Admissibility forces each individual affine form to be primitive. -/
theorem affine_coefficients_coprime
    (S : FiniteAffineSystem) (hAdm : S.Admissible)
    (L : AffineForm) (hL : L ∈ S.forms) :
    Nat.Coprime L.slope L.intercept := by
  by_contra h
  obtain ⟨p, hp, ha, hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  obtain ⟨r, _hr, hav⟩ := hAdm p hp
  have hd : p ∣ L.eval r := by
    unfold AffineForm.eval
    exact dvd_add (dvd_mul_of_dvd_left ha r) hb
  exact hav L hL (Nat.dvd_iff_mod_eq_zero.mp hd)

/-- Positive primitive coefficient pairs are determined by their ratio. -/
theorem affine_eq_of_cross_products
    (L K : AffineForm)
    (hLa : 0 < L.slope) (hKa : 0 < K.slope)
    (hL : Nat.Coprime L.slope L.intercept)
    (hK : Nat.Coprime K.slope K.intercept)
    (hcross : L.slope * K.intercept = K.slope * L.intercept) :
    L = K := by
  have hdivLK : L.slope ∣ K.slope := by
    have hdivprod : L.slope ∣ K.slope * L.intercept := by
      rw [← hcross]
      exact dvd_mul_right _ _
    exact hL.dvd_of_dvd_mul_right hdivprod
  have hdivKL : K.slope ∣ L.slope := by
    have hdivprod : K.slope ∣ L.slope * K.intercept := by
      rw [hcross]
      exact dvd_mul_right _ _
    exact hK.dvd_of_dvd_mul_right hdivprod
  have ha : L.slope = K.slope := Nat.dvd_antisymm hdivLK hdivKL
  have hmul : L.slope * L.intercept = L.slope * K.intercept := by
    calc
      L.slope * L.intercept = K.slope * L.intercept := by rw [ha]
      _ = L.slope * K.intercept := hcross.symm
  have hb : L.intercept = K.intercept :=
    Nat.eq_of_mul_eq_mul_left hLa hmul
  cases L
  cases K
  simp_all

/-- Each coefficient is bounded by the fixed finite-system envelope. -/
theorem affine_coefficients_le_envelope
    (S : FiniteAffineSystem) (L : AffineForm) (hL : L ∈ S.forms) :
    L.slope ≤ affineEnvelopeCoefficient S ∧
      L.intercept ≤ affineEnvelopeCoefficient S := by
  have h := Finset.single_le_sum
    (f := fun K : AffineForm => K.slope + K.intercept)
    (fun _ _ => Nat.zero_le _) hL
  unfold affineEnvelopeCoefficient
  omega

/-- A prime above the squared envelope exceeds every slope. -/
theorem slope_lt_of_large_prime
    (S : FiniteAffineSystem) (L : AffineForm) (hL : L ∈ S.forms)
    (p : ℕ) (hp : affineEnvelopeCoefficient S ^ 2 < p) :
    L.slope < p := by
  let A := affineEnvelopeCoefficient S
  have hA : 1 ≤ A := affineEnvelopeCoefficient_pos S
  have hAsq : A ≤ A ^ 2 := by
    calc
      A = A * 1 := by simp
      _ ≤ A * A := Nat.mul_le_mul_left A hA
      _ = A ^ 2 := by ring
  exact ((affine_coefficients_le_envelope S L hL).1.trans hAsq).trans_lt hp

/-- A prime above the squared envelope exceeds every coefficient cross product. -/
theorem cross_product_lt_of_large_prime
    (S : FiniteAffineSystem) (L K : AffineForm)
    (hL : L ∈ S.forms) (hK : K ∈ S.forms)
    (p : ℕ) (hp : affineEnvelopeCoefficient S ^ 2 < p) :
    L.slope * K.intercept < p := by
  have h := Nat.mul_le_mul
    (affine_coefficients_le_envelope S L hL).1
    (affine_coefficients_le_envelope S K hK).2
  rw [← pow_two] at h
  exact h.trans_lt hp

/-- A nonzero slope modulo a prime gives one affine root. -/
theorem affine_root_exists
    (L : AffineForm) (p : ℕ) (hp : p.Prime)
    (hLa : 0 < L.slope) (hLap : L.slope < p) :
    ∃ r : ℕ, r < p ∧ L.eval r % p = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have ha : (L.slope : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff L.slope p).mp hz
    exact (not_le_of_gt hLap) (Nat.le_of_dvd hLa hd)
  let z : ZMod p := -(L.intercept : ZMod p) / (L.slope : ZMod p)
  refine ⟨z.val, ZMod.val_lt z, ?_⟩
  have hz : (L.eval z.val : ZMod p) = 0 := by
    simp only [AffineForm.eval, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_zmod_val]
    dsimp [z]
    field_simp [ha] <;> ring
  have hd := (ZMod.natCast_eq_zero_iff (L.eval z.val) p).mp hz
  exact Nat.dvd_iff_mod_eq_zero.mp hd

/-- A common root at a sufficiently large prime forces identical forms. -/
theorem affine_eq_of_common_large_prime_root
    (S : FiniteAffineSystem) (hEligible : S.Eligible)
    (L K : AffineForm) (hL : L ∈ S.forms) (hK : K ∈ S.forms)
    (p r : ℕ) (hp : p.Prime)
    (hLarge : affineEnvelopeCoefficient S ^ 2 < p)
    (hrL : L.eval r % p = 0) (hrK : K.eval r % p = 0) :
    L = K := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hLz : (L.slope : ZMod p) * (r : ZMod p) +
      (L.intercept : ZMod p) = 0 := by
    have hz := (ZMod.natCast_eq_zero_iff (L.eval r) p).mpr
      (Nat.dvd_iff_mod_eq_zero.mpr hrL)
    simpa [AffineForm.eval, Nat.cast_add, Nat.cast_mul] using hz
  have hKz : (K.slope : ZMod p) * (r : ZMod p) +
      (K.intercept : ZMod p) = 0 := by
    have hz := (ZMod.natCast_eq_zero_iff (K.eval r) p).mpr
      (Nat.dvd_iff_mod_eq_zero.mpr hrK)
    simpa [AffineForm.eval, Nat.cast_add, Nat.cast_mul] using hz
  have hcrossZ :
      ((L.slope * K.intercept : ℕ) : ZMod p) =
        ((K.slope * L.intercept : ℕ) : ZMod p) := by
    push_cast
    calc
      _ = (L.slope : ZMod p) *
          ((K.slope : ZMod p) * (r : ZMod p) + (K.intercept : ZMod p)) -
          (K.slope : ZMod p) *
          ((L.slope : ZMod p) * (r : ZMod p) + (L.intercept : ZMod p)) +
          (K.slope : ZMod p) * (L.intercept : ZMod p) := by ring
      _ = _ := by rw [hKz, hLz]; ring
  have hcross := (ZMod.natCast_eq_natCast_iff'
    (L.slope * K.intercept) (K.slope * L.intercept) p).mp hcrossZ
  rw [Nat.mod_eq_of_lt
        (cross_product_lt_of_large_prime S L K hL hK p hLarge),
      Nat.mod_eq_of_lt
        (cross_product_lt_of_large_prime S K L hK hL p hLarge)] at hcross
  exact affine_eq_of_cross_products L K
    (hEligible.2.1 L hL) (hEligible.2.1 K hK)
    (affine_coefficients_coprime S hEligible.2.2 L hL)
    (affine_coefficients_coprime S hEligible.2.2 K hK) hcross

/-- Outside a finite head, killed residues are in bijection with the forms. -/
theorem localRootCount_eq_card_of_large_prime
    (S : FiniteAffineSystem) (hEligible : S.Eligible)
    (p : ℕ) (hp : p.Prime)
    (hLarge : affineEnvelopeCoefficient S ^ 2 < p) :
    S.localRootCount p = S.forms.card := by
  classical
  apply le_antisymm (localRootCount_le_card S hEligible.2.2 p hp)
  let roots := (Finset.range p).filter
    (fun r => ∃ L ∈ S.forms, L.eval r % p = 0)
  have witness (L : AffineForm) (hL : L ∈ S.forms) :
      ∃ r : ℕ, r < p ∧ L.eval r % p = 0 :=
    affine_root_exists L p hp (hEligible.2.1 L hL)
      (slope_lt_of_large_prime S L hL p hLarge)
  let pick (L : AffineForm) : ℕ :=
    if hL : L ∈ S.forms then Classical.choose (witness L hL) else 0
  have pick_spec (L : AffineForm) (hL : L ∈ S.forms) :
      pick L < p ∧ L.eval (pick L) % p = 0 := by
    unfold pick
    rw [dif_pos hL]
    exact Classical.choose_spec (witness L hL)
  change S.forms.card ≤ roots.card
  apply Finset.card_le_card_of_injOn pick
  · intro L hL
    have hs := pick_spec L hL
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hs.1, ⟨L, hL, hs.2⟩⟩
  · intro L hL K hK he
    have hLs := (pick_spec L hL).2
    have hKs := (pick_spec K hK).2
    rw [← he] at hKs
    exact affine_eq_of_common_large_prime_root S hEligible L K hL hK
      p (pick L) hp hLarge hLs hKs

#print axioms MasterPackage.AffineSingularSeriesLocalArithmeticV34.affine_coefficients_coprime
#print axioms MasterPackage.AffineSingularSeriesLocalArithmeticV34.affine_eq_of_cross_products
#print axioms MasterPackage.AffineSingularSeriesLocalArithmeticV34.affine_root_exists
#print axioms MasterPackage.AffineSingularSeriesLocalArithmeticV34.affine_eq_of_common_large_prime_root
#print axioms MasterPackage.AffineSingularSeriesLocalArithmeticV34.localRootCount_eq_card_of_large_prime

end MasterPackage.AffineSingularSeriesLocalArithmeticV34
