import MasterPackage.NativeStrippingFrontdoorV33

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.AffineSingularSeriesConvergenceV34

open ChallengerDefinitions
open ArithmeticSpecialisations
open AffineCorrelationSectorGPRib
open AffinePrimePowerNativeBoundV32
open AffineSingularSeriesPositivityV33

attribute [local instance] Classical.propDecidable

/-!
# V34: genuine convergence of every eligible affine singular series

Admissibility excludes any prime dividing both coefficients of an individual
form. Thus the forms are primitive. Two distinct primitive positive-slope
forms have unequal cross products.

For a fixed system let A = 1 + sum (slope + intercept).
For a prime p > A^2, every slope is nonzero modulo p, every form has one
root, and all roots are distinct: a collision would imply equality of the
cross products modulo p, both of which are strictly smaller than p.

Hence the local root count equals the number k of forms beyond this cutoff.
Bernoulli's inequality makes the singular factor at most one there. V33's
lower-deviation estimate then bounds its absolute deviation by k^2*2^k/p^2.
The finite exceptional head is harmless, and the p-series comparison gives
summable deviations and a genuinely convergent positive Euler product.

No conjectural arithmetic input is used for this convergence statement.
This file is prepared and uncompiled; all inherited proof evidence remains
source-bound.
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

/-- Positive primitive coefficient pairs are uniquely determined by their ratio. -/
theorem affine_eq_of_cross_products
    (L K : AffineForm) (hLa : 0 < L.slope) (hKa : 0 < K.slope)
    (hL : Nat.Coprime L.slope L.intercept)
    (hK : Nat.Coprime K.slope K.intercept)
    (hcross : L.slope * K.intercept = K.slope * L.intercept) :
    L = K := by
  have hdivLK : L.slope ∣ K.slope := by
    apply hL.dvd_of_dvd_mul_right
    rw [← hcross]
    exact dvd_mul_right _ _
  have hdivKL : K.slope ∣ L.slope := by
    apply hK.dvd_of_dvd_mul_right
    rw [hcross]
    exact dvd_mul_right _ _
  have ha : L.slope = K.slope := Nat.dvd_antisymm hdivLK hdivKL
  have hb : L.intercept = K.intercept := by
    apply Nat.eq_of_mul_eq_mul_left hLa
    calc
      L.slope * L.intercept = K.slope * L.intercept := by rw [ha]
      _ = L.slope * K.intercept := hcross.symm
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

/-- Large primes exceed every slope and cross product in the system. -/
theorem slope_lt_of_large_prime
    (S : FiniteAffineSystem) (L : AffineForm) (hL : L ∈ S.forms)
    (p : ℕ) (hp : affineEnvelopeCoefficient S ^ 2 < p) :
    L.slope < p := by
  let A := affineEnvelopeCoefficient S
  have hA : 1 ≤ A := affineEnvelopeCoefficient_pos S
  have hAsq : A ≤ A^2 := by
    calc
      A = A * 1 := by simp
      _ ≤ A * A := Nat.mul_le_mul_left A hA
      _ = A^2 := by ring
  exact ((affine_coefficients_le_envelope S L hL).1.trans hAsq).trans_lt hp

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

/-- Existence of a root for an affine form with slope nonzero modulo p. -/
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
  rw [Nat.mod_eq_of_lt (cross_product_lt_of_large_prime S L K hL hK p hLarge),
      Nat.mod_eq_of_lt (cross_product_lt_of_large_prime S K L hK hL p hLarge)]
    at hcross
  exact affine_eq_of_cross_products L K
    (hEligible.2.1 L hL) (hEligible.2.1 K hK)
    (affine_coefficients_coprime S hEligible.2.2 L hL)
    (affine_coefficients_coprime S hEligible.2.2 K hK) hcross

/-- Outside a finite head the killed residues are in bijection with the forms. -/
theorem localRootCount_eq_card_of_large_prime
    (S : FiniteAffineSystem) (hEligible : S.Eligible)
    (p : ℕ) (hp : p.Prime) (hLarge : affineEnvelopeCoefficient S ^ 2 < p) :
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

/-- Elementary Bernoulli lower bound for the denominator. -/
theorem one_sub_pow_ge_linear
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    1 - (k : ℝ)*t ≤ (1-t)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    calc
      _ ≤ (1-(k : ℝ)*t)*(1-t) := by
        have h : 0 ≤ (k : ℝ)*t^2 := by positivity
        nlinarith only [h]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr ht1)

/-- For large primes there is no positive deviation from one. -/
theorem singularFactor_le_one_of_large_prime
    (S : FiniteAffineSystem) (hEligible : S.Eligible)
    (p : ℕ) (hp : p.Prime) (hLarge : affineEnvelopeCoefficient S ^ 2 < p) :
    S.singularFactor p ≤ 1 := by
  unfold FiniteAffineSystem.singularFactor
  rw [if_pos hp, localRootCount_eq_card_of_large_prime S hEligible p hp hLarge]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have ht0 : 0 ≤ 1/(p : ℝ) := by positivity
  have ht1 : 1/(p : ℝ) < 1 := (div_lt_iff₀ hp0).2 (by linarith)
  have hb : 0 < (1-1/(p : ℝ))^S.forms.card :=
    pow_pos (sub_pos.mpr ht1) _
  apply (div_le_iff₀ hb).2
  have h := one_sub_pow_ge_linear (1/(p : ℝ)) ht0 ht1.le S.forms.card
  simpa [div_eq_mul_inv, mul_assoc] using h

/-- Absolute local-factor deviation is bounded by a summable p-series tail. -/
theorem singularFactor_abs_defect_of_large
    (S : FiniteAffineSystem) (hEligible : S.Eligible)
    (p : ℕ) (hLarge : affineEnvelopeCoefficient S ^ 2 < p) :
    |S.singularFactor p - 1| ≤
      ((S.forms.card : ℝ)^2 * (2 : ℝ)^S.forms.card)/(p : ℝ)^2 := by
  by_cases hp : p.Prime
  · have hle := singularFactor_le_one_of_large_prime S hEligible p hp hLarge
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    exact singularFactor_lower_defect_bound S hEligible.2.2 p
  · simp only [FiniteAffineSystem.singularFactor, if_neg hp, sub_self, abs_zero]
    positivity

/-- The actual local factors differ absolutely summably from one. -/
theorem ELIGIBLE_SINGULAR_FACTOR_ABS_SUMMABLE
    (S : FiniteAffineSystem) (hEligible : S.Eligible) :
    Summable (fun p : ℕ => |S.singularFactor p - 1|) := by
  let N := affineEnvelopeCoefficient S ^ 2 + 1
  let D : ℝ := (S.forms.card : ℝ)^2 * (2 : ℝ)^S.forms.card
  have hmajor : Summable (fun p : ℕ => D/(p : ℝ)^2) := by
    have h : Summable (fun p : ℕ => ((p : ℝ)^2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by decide)
    simpa only [div_eq_mul_inv] using h.mul_left D
  apply (summable_nat_add_iff N).1
  exact ((summable_nat_add_iff N).2 hmajor).of_nonneg_of_le
    (fun _ => abs_nonneg _) (fun p => by
      have hN : affineEnvelopeCoefficient S ^ 2 < p+N := by
        dsimp [N]
        omega
      exact singularFactor_abs_defect_of_large S hEligible (p+N) hN)

/-- Genuine multipliability of every eligible affine singular series. -/
theorem ELIGIBLE_SINGULAR_SERIES_CONVERGES
    (S : FiniteAffineSystem) (hEligible : S.Eligible) :
    S.SingularSeriesConverges := by
  have hnorm : Summable (fun p : ℕ => ‖S.singularFactor p - 1‖) := by
    simpa only [Real.norm_eq_abs] using
      ELIGIBLE_SINGULAR_FACTOR_ABS_SUMMABLE S hEligible
  have hsum : Summable (fun p : ℕ => S.singularFactor p - 1) :=
    hnorm.of_norm
  have hlog : Summable (fun p : ℕ => Real.log (S.singularFactor p)) := by
    convert Real.summable_log_one_add_of_summable hsum using 1
    funext p
    congr 1
    ring
  exact Real.multipliable_of_summable_log
    (singularFactor_pos S hEligible.2.2) hlog

/-- The literal product is both convergent and positive, without totalization. -/
theorem ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE
    (S : FiniteAffineSystem) (hEligible : S.Eligible) :
    S.SingularSeriesConverges ∧ 0 < S.singularSeries := by
  have h := ELIGIBLE_SINGULAR_SERIES_CONVERGES S hEligible
  exact ⟨h, ELIGIBLE_SINGULAR_SERIES_POS_OF_CONVERGENCE S hEligible.2.2 h⟩

/-- Construct the previously explicit affine-series provider. -/
theorem NATIVE_AFFINE_SINGULAR_SERIES_SECTOR :
    AffineSingularSeriesSector :=
  ELIGIBLE_SINGULAR_SERIES_CONVERGES

/-- Use genuine convergence, not totalized tprod, to construct stripping. -/
theorem NATIVE_AFFINE_STRIPPING_OF_GENUINE_CONVERGENCE :
    AffinePrimePowerStrippingV31.AffinePrimePowerStrippingProvider :=
  NATIVE_STRIPPING_OF_POSITIVE_SINGULAR_SERIES
    (fun S hEligible =>
      (ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE S hEligible).2)

/-- The normalized correlation directly reconstructs the affine-tail law. -/
theorem NORMALIZED_AFFINE_CORRELATION_TO_AFFINE_TAIL
    (h : AffineNormalizedCorrelationSector) :
    AffineTailPrimeCountPositiveSector :=
  AffinePrimePowerStrippingV31.AFFINE_CORRELATION_AND_STRIPPING_TO_AFFINE_TAIL
    h NATIVE_AFFINE_STRIPPING_OF_GENUINE_CONVERGENCE

/-- The only conjectural part of the full affine law is its correlation. -/
theorem AFFINE_HARDY_LITTLEWOOD_IFF_NORMALIZED_CORRELATION :
    AffineSector ↔ AffineNormalizedCorrelationSector :=
  ⟨fun h => (AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION.mp h).2,
    fun h => AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION.mpr
      ⟨NATIVE_AFFINE_SINGULAR_SERIES_SECTOR, h⟩⟩

/-- Literal Dickson from the normalized affine correlation alone. -/
theorem NORMALIZED_AFFINE_CORRELATION_TO_DICKSON
    (h : AffineNormalizedCorrelationSector) :
    FiniteAffineSystem.DicksonConjecture :=
  AFFINE_TAIL_PRIME_COUNT_POSITIVE_TO_DICKSON
    (NORMALIZED_AFFINE_CORRELATION_TO_AFFINE_TAIL h)

/-- Literal TPC from the normalized affine correlation alone. -/
theorem NORMALIZED_AFFINE_CORRELATION_TO_TPC
    (h : AffineNormalizedCorrelationSector) :
    AttackOnTPC.TwinPrimeConjecture :=
  AffineTailTwinReductionV30.AFFINE_TAIL_TO_TWIN_PRIME
    (NORMALIZED_AFFINE_CORRELATION_TO_AFFINE_TAIL h)

open SectorIdentity
open GPTraceMomentRib

/-- Standalone affine GP criterion, without a zero-line or one-point provider. -/
theorem AFFINE_HARDY_LITTLEWOOD_IFF_LITERAL_GP :
    AffineSector ↔ GPTraceMomentAt affineCorrelationTraceData .affineCorrelation :=
  AFFINE_HARDY_LITTLEWOOD_IFF_NORMALIZED_CORRELATION.trans
    AFFINE_CORRELATION_SECTOR_IFF_TRACE

theorem LITERAL_AFFINE_GP_TO_TPC
    (h : GPTraceMomentAt affineCorrelationTraceData .affineCorrelation) :
    AttackOnTPC.TwinPrimeConjecture :=
  NORMALIZED_AFFINE_CORRELATION_TO_TPC (AFFINE_CORRELATION_TRACE_TO_SECTOR h)

theorem LITERAL_AFFINE_GP_TO_DICKSON
    (h : GPTraceMomentAt affineCorrelationTraceData .affineCorrelation) :
    FiniteAffineSystem.DicksonConjecture :=
  NORMALIZED_AFFINE_CORRELATION_TO_DICKSON (AFFINE_CORRELATION_TRACE_TO_SECTOR h)

end MasterPackage.AffineSingularSeriesConvergenceV34

#print axioms MasterPackage.AffineSingularSeriesConvergenceV34.affine_coefficients_coprime
#print axioms MasterPackage.AffineSingularSeriesConvergenceV34.localRootCount_eq_card_of_large_prime
#print axioms MasterPackage.AffineSingularSeriesConvergenceV34.ELIGIBLE_SINGULAR_FACTOR_ABS_SUMMABLE
#print axioms MasterPackage.AffineSingularSeriesConvergenceV34.ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE
#print axioms MasterPackage.AffineSingularSeriesConvergenceV34.NATIVE_AFFINE_SINGULAR_SERIES_SECTOR
#print axioms MasterPackage.AffineSingularSeriesConvergenceV34.AFFINE_HARDY_LITTLEWOOD_IFF_LITERAL_GP
#print axioms MasterPackage.AffineSingularSeriesConvergenceV34.LITERAL_AFFINE_GP_TO_TPC
#print axioms MasterPackage.AffineSingularSeriesConvergenceV34.LITERAL_AFFINE_GP_TO_DICKSON

#print axioms MasterPackage.AffineSingularSeriesConvergenceV34.NATIVE_AFFINE_STRIPPING_OF_GENUINE_CONVERGENCE
#print axioms MasterPackage.AffineSingularSeriesConvergenceV34.NORMALIZED_AFFINE_CORRELATION_TO_AFFINE_TAIL
