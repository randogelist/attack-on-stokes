import MasterPackage.AffinePrimePowerNativeBoundV32

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.AffineSingularSeriesPositivityV33

open ChallengerDefinitions
open ArithmeticSpecialisations
open AffineTailTwinReductionV30
open AffinePrimePowerStrippingV31
open AffinePrimePowerNativeBoundV32

attribute [local instance] Classical.propDecidable

/-!
# V33: positive singular series for all eligible affine systems

Admissibility implies each local factor is strictly positive and that each
individual form has at most one root modulo a prime. Hence the number of
killed residues is bounded by the number k of forms.

For t = 1/p, the elementary estimate

  (1-t)^k <= 1-k*t+k^2*t^2

implies 1 - F_S(p) <= k^2*2^k/p^2. The negative deviations from one
are absolutely summable. The product of min(1,F_S(p)) is therefore positive,
and comparison gives positivity of the original product whenever it converges.

The general positivity statement for Lean's total tprod also holds in the
nonmultipliable case because tprod then equals 1. That convention is NOT
a convergence proof. The full affine correlation sector already explicitly
requires Multipliable. For the twin pattern we additionally prove actual
multipliability below.

This module supplies the V32 positivity input without a new AX or WX field.
Prepared source only; no native work-check evidence is asserted.
-/

/-- A single affine form in an admissible system has at most one root mod p. -/
theorem affine_root_unique
    (S : FiniteAffineSystem) (hAdm : S.Admissible)
    (L : AffineForm) (hL : L ∈ S.forms)
    (p r s : ℕ) (hp : p.Prime) (hr : r < p) (hs : s < p)
    (hr0 : L.eval r % p = 0) (hs0 : L.eval s % p = 0) :
    r = s := by
  have hndvd : ¬ p ∣ L.slope := by
    intro hdvd
    have hSlope : Nat.ModEq p L.slope 0 :=
      Nat.modEq_zero_iff_dvd.mpr hdvd
    have hConst (n : ℕ) : Nat.ModEq p (L.eval n) L.intercept := by
      simpa [AffineForm.eval] using
        (hSlope.mul_right n).add_right L.intercept
    have hIntercept : L.intercept % p = 0 := by
      have h := hConst r
      change L.eval r % p = L.intercept % p at h
      exact h.symm.trans hr0
    obtain ⟨a, _ha, hAvoid⟩ := hAdm p hp
    have h := hConst a
    change L.eval a % p = L.intercept % p at h
    exact hAvoid L hL (h.trans hIntercept)
  have he : Nat.ModEq p (L.eval r) (L.eval s) := hr0.trans hs0.symm
  have hMul : Nat.ModEq p (L.slope * r) (L.slope * s) :=
    Nat.ModEq.add_right_cancel' L.intercept he
  have hCoprime : Nat.Coprime p L.slope :=
    hp.coprime_iff_not_dvd.mpr hndvd
  have hrs := Nat.ModEq.cancel_left_of_coprime hCoprime hMul
  change r % p = s % p at hrs
  rwa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at hrs

/-- Admissibility excludes at least one of the p residue classes. -/
theorem localRootCount_lt_prime
    (S : FiniteAffineSystem) (hAdm : S.Admissible) (p : ℕ) (hp : p.Prime) :
    S.localRootCount p < p := by
  classical
  obtain ⟨r, hr, hAvoid⟩ := hAdm p hp
  let roots := (Finset.range p).filter
    (fun a => ∃ L ∈ S.forms, L.eval a % p = 0)
  have hrange : r ∈ Finset.range p := Finset.mem_range.mpr hr
  have hsub : roots ⊆ (Finset.range p).erase r := by
    intro a ha
    have hm := Finset.mem_filter.mp ha
    apply Finset.mem_erase.mpr
    refine ⟨?_, hm.1⟩
    intro he
    subst a
    obtain ⟨L, hL, hzero⟩ := hm.2
    exact hAvoid L hL hzero
  change roots.card < p
  calc
    _ ≤ ((Finset.range p).erase r).card := Finset.card_le_card hsub
    _ < p := by
      simpa using Finset.card_erase_lt_of_mem hrange

/-- Inject killed residues into the finite family of forms by selecting a witness. -/
theorem localRootCount_le_card
    (S : FiniteAffineSystem) (hAdm : S.Admissible) (p : ℕ) (hp : p.Prime) :
    S.localRootCount p ≤ S.forms.card := by
  classical
  let roots := (Finset.range p).filter
    (fun a => ∃ L ∈ S.forms, L.eval a % p = 0)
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
  change roots.card ≤ S.forms.card
  apply Finset.card_le_card_of_injOn pick
  · intro r hr
    exact (pick_spec r hr).1
  · intro r hr s hs hEq
    have hr' : r ∈ roots := hr
    have hs' : s ∈ roots := hs
    have hR := pick_spec r hr'
    have hS := pick_spec s hs'
    rw [← hEq] at hS
    exact affine_root_unique S hAdm (pick r) hR.1 p r s hp
      (Finset.mem_range.mp (Finset.mem_filter.mp hr').1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hs').1) hR.2 hS.2

/-- Every local factor of an admissible affine system is strictly positive. -/
theorem singularFactor_pos
    (S : FiniteAffineSystem) (hAdm : S.Admissible) (p : ℕ) :
    0 < S.singularFactor p := by
  unfold FiniteAffineSystem.singularFactor
  by_cases hp : p.Prime
  · rw [if_pos hp]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : 0 < (p : ℝ) := by linarith
    have hroot : (S.localRootCount p : ℝ) < p := by
      exact_mod_cast localRootCount_lt_prime S hAdm p hp
    have hnum : 0 < 1 - (S.localRootCount p : ℝ) / (p : ℝ) := by
      apply sub_pos.mpr
      exact (div_lt_iff₀ hp0).2 (by simpa using hroot)
    have hden : 0 < 1 - 1 / (p : ℝ) := by
      apply sub_pos.mpr
      exact (div_lt_iff₀ hp0).2 (by linarith)
    exact div_pos hnum (pow_pos hden _)
  · simp [hp]

/-- A quadratic upper bound for the binomial denominator, valid for all k. -/
theorem one_sub_pow_le_quadratic
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    (1 - t)^k ≤ 1 - (k : ℝ)*t + (k : ℝ)^2*t^2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    calc
      _ ≤ (1 - (k : ℝ)*t + (k : ℝ)^2*t^2)*(1-t) :=
        mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr ht1)
      _ = 1 - ((k : ℝ)+1)*t + ((k : ℝ)+1)^2*t^2 -
          ((k : ℝ)+1)*t^2 - (k : ℝ)^2*t^3 := by ring
      _ ≤ _ := by
        have h1 : 0 ≤ ((k : ℝ)+1)*t^2 := by positivity
        have h2 : 0 ≤ (k : ℝ)^2*t^3 := by positivity
        linarith

/-- An admissible local factor can fall below one only by O(k^2 2^k / p^2). -/
theorem singularFactor_lower_defect_bound
    (S : FiniteAffineSystem) (hAdm : S.Admissible) (p : ℕ) :
    1 - S.singularFactor p ≤
      ((S.forms.card : ℝ)^2 * (2 : ℝ)^S.forms.card) / (p : ℝ)^2 := by
  classical
  by_cases hp : p.Prime
  · let k := S.forms.card
    let x : ℝ := p
    let t : ℝ := 1/x
    let b : ℝ := (1-t)^k
    have hx2 : 2 ≤ x := by dsimp [x]; exact_mod_cast hp.two_le
    have hx0 : 0 < x := by linarith
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    have htHalf : t ≤ 1/2 := by
      dsimp [t]
      apply (div_le_iff₀ hx0).2
      linarith
    have ht1 : t ≤ 1 := by linarith
    have hb0 : 0 < b := by
      dsimp [b]
      exact pow_pos (by linarith) _
    have hbLow : (1/2 : ℝ)^k ≤ b := by
      dsimp [b]
      exact pow_le_pow_left₀ (by norm_num) (by linarith) _
    have hbScaled : 1 ≤ (2 : ℝ)^k * b := by
      calc
        1 = (2 : ℝ)^k * (1/2 : ℝ)^k := by
          rw [← mul_pow]
          norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hbLow (by positivity)
    have hr : (S.localRootCount p : ℝ) ≤ (k : ℝ) := by
      dsimp [k]
      exact_mod_cast localRootCount_le_card S hAdm p hp
    have hrT := mul_le_mul_of_nonneg_right hr ht0
    have hq := one_sub_pow_le_quadratic t ht0 ht1 k
    have hbad : b - (1 - (S.localRootCount p : ℝ)*t) ≤ (k : ℝ)^2*t^2 := by
      dsimp [b]
      linarith only [hq, hrT]
    have hfactor :
        S.singularFactor p = (1 - (S.localRootCount p : ℝ)*t)/b := by
      simp [FiniteAffineSystem.singularFactor, hp, x, t, b, k, div_eq_mul_inv]
    have hscale : (k : ℝ)^2*t^2/b ≤ (k : ℝ)^2*t^2*(2 : ℝ)^k := by
      apply (div_le_iff₀ hb0).2
      have h := mul_le_mul_of_nonneg_left hbScaled
        (show 0 ≤ (k : ℝ)^2*t^2 by positivity)
      simpa only [mul_one, mul_assoc] using h
    calc
      1 - S.singularFactor p = (b - (1 - (S.localRootCount p : ℝ)*t))/b := by
        rw [hfactor]
        field_simp [hb0.ne'] <;> ring
      _ ≤ (k : ℝ)^2*t^2/b := div_le_div_of_nonneg_right hbad hb0.le
      _ ≤ (k : ℝ)^2*t^2*(2 : ℝ)^k := hscale
      _ = _ := by
        dsimp [t, x, k]
        rw [div_pow, one_pow]
        ring
  · rw [FiniteAffineSystem.singularFactor, if_neg hp, sub_self]
    positivity

/-- Summable lower defects of positive factors give a positive convergent product,
    without requiring upper defects to be summable. -/
theorem tprod_pos_of_summable_lower_defect
    (f : ℕ → ℝ) (hf : ∀ n, 0 < f n) (D : ℝ) (hD : 0 ≤ D)
    (hb : ∀ n, 1 - f n ≤ D / (n : ℝ)^2)
    (hm : Multipliable f) :
    0 < ∏' n, f n := by
  let g : ℕ → ℝ := fun n => min 1 (f n)
  have hg (n : ℕ) : 0 < g n := lt_min zero_lt_one (hf n)
  have hgs (n : ℕ) : g n ≤ 1 := min_le_left _ _
  have hmajor : Summable (fun n : ℕ => D / (n : ℝ)^2) := by
    have h : Summable (fun n : ℕ => ((n : ℝ)^2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by decide)
    simpa only [div_eq_mul_inv] using h.mul_left D
  have hsum : Summable (fun n : ℕ => 1 - g n) := by
    apply hmajor.of_nonneg_of_le
    · intro n
      exact sub_nonneg.mpr (hgs n)
    · intro n
      dsimp [g]
      by_cases hn : f n ≤ 1
      · rw [min_eq_right hn]
        exact hb n
      · rw [min_eq_left (le_of_lt (lt_of_not_ge hn)), sub_self]
        positivity
  have hdiff : Summable (fun n : ℕ => g n - 1) := by
    simpa only [neg_sub] using hsum.neg
  have hlog : Summable (fun n : ℕ => Real.log (g n)) := by
    convert Real.summable_log_one_add_of_summable hdiff using 1
    funext n
    congr 1
    ring
  have hprod : HasProd g (Real.exp (∑' n, Real.log (g n))) :=
    Real.hasProd_of_hasSum_log hg hlog.hasSum
  have hle : Real.exp (∑' n, Real.log (g n)) ≤ ∏' n, f n := by
    apply le_of_tendsto_of_tendsto' hprod hm.hasProd
    intro s
    apply Finset.prod_le_prod
    · intro n _hn
      exact (hg n).le
    · intro n _hn
      exact min_le_right _ _
  exact (Real.exp_pos _).trans_le hle

/-- The actual singular-series product is strictly positive when multipliable. -/
theorem ELIGIBLE_SINGULAR_SERIES_POS_OF_CONVERGENCE
    (S : FiniteAffineSystem) (hAdm : S.Admissible)
    (hm : S.SingularSeriesConverges) :
    0 < S.singularSeries := by
  unfold FiniteAffineSystem.singularSeries
  exact tprod_pos_of_summable_lower_defect S.singularFactor
    (singularFactor_pos S hAdm)
    ((S.forms.card : ℝ)^2 * (2 : ℝ)^S.forms.card) (by positivity)
    (singularFactor_lower_defect_bound S hAdm) hm

/-- Positivity of the totalized Lean singularSeries value. This does not claim
    convergence in the default branch. The affine HL law includes convergence. -/
theorem ELIGIBLE_SINGULAR_SERIES_POS
    (S : FiniteAffineSystem) (hEligible : S.Eligible) :
    0 < S.singularSeries := by
  by_cases hm : S.SingularSeriesConverges
  · exact ELIGIBLE_SINGULAR_SERIES_POS_OF_CONVERGENCE S hEligible.2.2 hm
  · unfold FiniteAffineSystem.singularSeries
    rw [tprod_eq_one_of_not_multipliable hm]
    norm_num

/-- V31's stripping obligation is now supplied by native arithmetic
    at source level, with no positivity assumption in the statement. -/
theorem NATIVE_AFFINE_PRIME_POWER_STRIPPING :
    AffinePrimePowerStrippingProvider :=
  NATIVE_STRIPPING_OF_POSITIVE_SINGULAR_SERIES ELIGIBLE_SINGULAR_SERIES_POS

/-- Literal twin system with two distinct forms. -/
theorem twin_forms_card :
    (pairPattern 2).toAffineSystem.forms.card = 2 := by
  change (({0, 2} : Finset ℕ).image
    (fun a => (⟨1, a⟩ : AffineForm))).card = 2
  rw [Finset.card_image_of_injective]
  · exact Finset.card_pair (by omega : (0 : ℕ) ≠ 2)
  · intro a b hab
    exact congrArg AffineForm.intercept hab

/-- Zero is killed by the first form of the twin pattern. -/
theorem twin_zero_is_root (p : ℕ) (hp : p.Prime) :
    0 ∈ (Finset.range p).filter
      (fun r => ∃ L ∈ (pairPattern 2).toAffineSystem.forms,
        L.eval r % p = 0) := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr hp.pos, ⟨⟨1, 0⟩, ?_, ?_⟩⟩
  · change (⟨1, 0⟩ : AffineForm) ∈
      ((pairPattern 2).shifts.image (fun a => (⟨1, a⟩ : AffineForm)))
    exact Finset.mem_image.mpr ⟨0, by simp [pairPattern], rfl⟩
  · simp [AffineForm.eval]

/-- At every odd prime, the second form also kills the distinct residue p-2. -/
theorem twin_second_root (p : ℕ) (hp3 : 3 ≤ p) :
    p - 2 ∈ (Finset.range p).filter
      (fun r => ∃ L ∈ (pairPattern 2).toAffineSystem.forms,
        L.eval r % p = 0) := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr (by omega), ⟨⟨1, 2⟩, ?_, ?_⟩⟩
  · change (⟨1, 2⟩ : AffineForm) ∈
      ((pairPattern 2).shifts.image (fun a => (⟨1, a⟩ : AffineForm)))
    exact Finset.mem_image.mpr ⟨2, by simp [pairPattern], rfl⟩
  · have heq : (⟨1, 2⟩ : AffineForm).eval (p - 2) = p := by
      simp only [AffineForm.eval, one_mul]
      omega
    rw [heq, Nat.mod_self]

theorem twin_root_count_two :
    (pairPattern 2).toAffineSystem.localRootCount 2 = 1 := by
  have hlt := localRootCount_lt_prime
    (pairPattern 2).toAffineSystem twinPair_admissible 2 Nat.prime_two
  have hpos : 0 < (pairPattern 2).toAffineSystem.localRootCount 2 := by
    unfold FiniteAffineSystem.localRootCount
    exact Finset.card_pos.mpr ⟨0, twin_zero_is_root 2 Nat.prime_two⟩
  omega

theorem twin_root_count_odd_prime (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    (pairPattern 2).toAffineSystem.localRootCount p = 2 := by
  classical
  have hupper := localRootCount_le_card
    (pairPattern 2).toAffineSystem twinPair_admissible p hp
  rw [twin_forms_card] at hupper
  apply le_antisymm hupper
  unfold FiniteAffineSystem.localRootCount
  have hsub : ({0, p - 2} : Finset ℕ) ⊆
      (Finset.range p).filter
        (fun r => ∃ L ∈ (pairPattern 2).toAffineSystem.forms,
          L.eval r % p = 0) := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact twin_zero_is_root p hp
    · exact twin_second_root p hp3
  have hc := Finset.card_le_card hsub
  have hne : (0 : ℕ) ≠ p - 2 := by omega
  rw [Finset.card_pair hne] at hc
  exact hc

/-- Exact factor at the exceptional prime 2. -/
theorem twin_factor_two :
    (pairPattern 2).toAffineSystem.singularFactor 2 = 2 := by
  norm_num [FiniteAffineSystem.singularFactor, Nat.prime_two,
    twin_root_count_two, twin_forms_card]

/-- Literal Euler factor at each odd prime. -/
theorem twin_factor_odd_prime (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    (pairPattern 2).toAffineSystem.singularFactor p =
      1 - 1 / ((p : ℝ)-1)^2 := by
  rw [FiniteAffineSystem.singularFactor, if_pos hp,
    twin_root_count_odd_prime p hp hp3, twin_forms_card]
  have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hp0 : 0 < (p : ℝ) := by linarith
  have hp1 : 0 < (p : ℝ)-1 := by linarith
  have hden : 0 < 1 - 1 / (p : ℝ) := by
    apply sub_pos.mpr
    exact (div_lt_iff₀ hp0).2 (by linarith)
  push_cast
  field_simp [hp0.ne', hp1.ne', hden.ne'] <;> ring

/-- The full twin factor deviation (not just the lower deviation) is summable. -/
theorem twin_factor_abs_defect (p : ℕ) :
    |(pairPattern 2).toAffineSystem.singularFactor p - 1| ≤
      4 / (p : ℝ)^2 := by
  by_cases hp : p.Prime
  · by_cases hp2 : p = 2
    · subst p
      norm_num [twin_factor_two]
    · have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      have hp0 : 0 < (p : ℝ) := by linarith
      have hp1 : 0 < (p : ℝ)-1 := by linarith
      rw [twin_factor_odd_prime p hp hp3]
      rw [show (1 - 1 / ((p : ℝ)-1)^2) - 1 =
        -(1 / ((p : ℝ)-1)^2) by ring, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ 1 / ((p : ℝ)-1)^2)]
      apply (div_le_div_iff₀ (sq_pos_of_pos hp1) (sq_pos_of_pos hp0)).2
      have h := mul_nonneg (show 0 ≤ (p : ℝ)-2 by linarith)
        (show 0 ≤ 3*(p : ℝ)-2 by linarith)
      nlinarith only [h]
  · simp only [FiniteAffineSystem.singularFactor, if_neg hp, sub_self, abs_zero]
    positivity

/-- Genuine convergence of the twin Euler product. -/
theorem TWIN_SINGULAR_SERIES_CONVERGES :
    (pairPattern 2).SingularSeriesConverges := by
  change Multipliable (pairPattern 2).toAffineSystem.singularFactor
  let f := (pairPattern 2).toAffineSystem.singularFactor
  have hmajor : Summable (fun n : ℕ => 4 / (n : ℝ)^2) := by
    have h : Summable (fun n : ℕ => ((n : ℝ)^2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by decide)
    simpa only [div_eq_mul_inv] using h.mul_left 4
  have hnorm : Summable (fun n : ℕ => ‖f n - 1‖) :=
    hmajor.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => by rw [Real.norm_eq_abs]; exact twin_factor_abs_defect n)
  have hsum : Summable (fun n : ℕ => f n - 1) := hnorm.of_norm
  have hlog : Summable (fun n : ℕ => Real.log (f n)) := by
    convert Real.summable_log_one_add_of_summable hsum using 1
    funext n
    congr 1
    ring
  exact Real.multipliable_of_summable_log
    (singularFactor_pos (pairPattern 2).toAffineSystem twinPair_admissible) hlog

/-- The genuine convergent twin product is positive, not the default tprod. -/
theorem TWIN_SINGULAR_SERIES_POS :
    0 < (pairPattern 2).singularSeries :=
  ELIGIBLE_SINGULAR_SERIES_POS_OF_CONVERGENCE
    (pairPattern 2).toAffineSystem twinPair_admissible
    TWIN_SINGULAR_SERIES_CONVERGES

theorem HARDY_LITTLEWOOD_FIXED_SHIFT_TO_TPC
    (h : FixedShiftSector) : AttackOnTPC.TwinPrimeConjecture :=
  HARDY_LITTLEWOOD_FIXED_SHIFT_AND_POSITIVE_TWIN_SERIES_TO_TPC
    h TWIN_SINGULAR_SERIES_POS

theorem HARDY_LITTLEWOOD_PRIME_PAIR_TO_TPC
    (h : PrimePairSector) : AttackOnTPC.TwinPrimeConjecture :=
  TWIN_PAIR_SECTOR_AND_POSITIVE_SERIES_TO_TPC
    (PRIME_PAIR_SECTOR_TO_TWIN_PAIR h) TWIN_SINGULAR_SERIES_POS

theorem AFFINE_HARDY_LITTLEWOOD_TO_DICKSON_NATIVE
    (h : AffineSector) : FiniteAffineSystem.DicksonConjecture := by
  apply AFFINE_TAIL_PRIME_COUNT_POSITIVE_TO_DICKSON
  apply AFFINE_CORRELATION_AND_STRIPPING_TO_AFFINE_TAIL
  · intro S hEligible
    exact (h S hEligible).2
  · exact NATIVE_AFFINE_PRIME_POWER_STRIPPING

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open GPTraceMomentRib
open CanonicalGPHVRRib
open MomentBKQRRib
open AHVRCanonicalGPBridgeV26
open GPMasterInputV27
open CanonicalAllSectorGPMasterV28
open MasterObligationsV5
open ReducedCanonicalGPMasterV31

/-- Literal TPC directly from canonical affine correlation, no separate twin
    or stripping coordinate and no positivity provider. -/
theorem CANONICAL_AFFINE_CORRELATION_GP_TO_TPC
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U)
    (hGP : GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (canonicalAllSectorHausdorffData U AX P)) .affineCorrelation) :
    AttackOnTPC.TwinPrimeConjecture :=
  CANONICAL_AFFINE_CORRELATION_GP_TO_TPC_OF_POSITIVE_TWIN_SERIES
    U AX P hGP TWIN_SINGULAR_SERIES_POS

theorem CANONICAL_AFFINE_CORRELATION_GP_TO_TWIN_GP
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U)
    (hGP : GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (canonicalAllSectorHausdorffData U AX P)) .affineCorrelation) :
    GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (canonicalAllSectorHausdorffData U AX P)) .twinPair :=
  CANONICAL_AFFINE_CORRELATION_GP_TO_TWIN_GP_OF_POSITIVE_TWIN_SERIES
    U AX P hGP TWIN_SINGULAR_SERIES_POS

/-- The V31 three-sector root requires no extra stripping or positivity input. -/
theorem MASTER_AHVR_IFF_THREE_SECTOR_GP_NATIVE_STRIPPING
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U) :
    MASTER_FORMULATION_AHVR_MINIMAL U AX ↔
      MASTER_FORMULATION_GP_THREE_SECTOR U AX P :=
  MASTER_AHVR_IFF_THREE_SECTOR_GP U AX P NATIVE_AFFINE_PRIME_POWER_STRIPPING

end MasterPackage.AffineSingularSeriesPositivityV33

#print axioms MasterPackage.AffineSingularSeriesPositivityV33.localRootCount_le_card
#print axioms MasterPackage.AffineSingularSeriesPositivityV33.singularFactor_lower_defect_bound
#print axioms MasterPackage.AffineSingularSeriesPositivityV33.ELIGIBLE_SINGULAR_SERIES_POS_OF_CONVERGENCE
#print axioms MasterPackage.AffineSingularSeriesPositivityV33.NATIVE_AFFINE_PRIME_POWER_STRIPPING
#print axioms MasterPackage.AffineSingularSeriesPositivityV33.HARDY_LITTLEWOOD_FIXED_SHIFT_TO_TPC
#print axioms MasterPackage.AffineSingularSeriesPositivityV33.HARDY_LITTLEWOOD_PRIME_PAIR_TO_TPC
#print axioms MasterPackage.AffineSingularSeriesPositivityV33.AFFINE_HARDY_LITTLEWOOD_TO_DICKSON_NATIVE
#print axioms MasterPackage.AffineSingularSeriesPositivityV33.CANONICAL_AFFINE_CORRELATION_GP_TO_TPC
#print axioms MasterPackage.AffineSingularSeriesPositivityV33.MASTER_AHVR_IFF_THREE_SECTOR_GP_NATIVE_STRIPPING

#print axioms MasterPackage.AffineSingularSeriesPositivityV33.TWIN_SINGULAR_SERIES_CONVERGES
#print axioms MasterPackage.AffineSingularSeriesPositivityV33.TWIN_SINGULAR_SERIES_POS
