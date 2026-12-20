import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindClassSeries
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeShared

/-!
# WX-02. Testing the ordinary coefficients already used by WX-01

On the ordinary ideal-class sector, a single finite Dirichlet polynomial
can replace the unbounded sequence of comparisons with ideal counts.
Membership in that sector remains a separate arithmetic identification.
Only coefficients at positive indices enter either comparison.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02.ClassTest

open Filter NumberField
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {a b : ℕ → ℂ}

def Same (a b : ℕ → ℂ) : Prop := ∀ n : ℕ, n ≠ 0 → a n = b n

theorem Same.sample_eq (h : Same a b) (N : ℕ) : sample a N = sample b N := by
  unfold sample
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [h n (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)]

theorem Same.expansion {χ : ClassCharacter K} (h : Same a (coefficient χ))
    {s : ℂ} (hs : 1 < s.re) : LSeriesHasSum a s (series χ s) :=
  (LSeriesHasSum_congr (f := a) (g := coefficient χ) s _
    (fun {n} hn => h n hn)).mpr (ClassTest.expansion χ hs)

theorem ideal_counts (K : Type) [Field K] [NumberField K] :
    Same (WX01.idealCounts K) (coefficient (1 : ClassCharacter K)) := by
  have ha (s : ℂ) (hs : 1 < s.re) : LSeriesHasSum (WX01.idealCounts K) s
      (series (1 : ClassCharacter K) s) := by
    have hc : LSeriesSummable (WX01.idealCounts K) s := by
      by_contra hn
      exact zeta_ne_zero K hs (LSeries.eq_zero_of_not_LSeriesSummable _ _ hn)
    rw [series_one K hs]
    exact hc.LSeriesHasSum
  exact fun _ hn => coefficient_unique _ ha hn

/-- This hypothesis keeps the arithmetic restriction separate from
the finite test. No character label appears in the test itself. -/
def Member (K : Type) [Field K] [NumberField K] (a : ℕ → ℂ) : Prop :=
  ∃ χ : ClassCharacter K, Same a (coefficient χ)

def Pass (K : Type) [Field K] [NumberField K] (a : ℕ → ℂ) : Prop :=
  ‖sample (WX01.idealCounts K) (cutoff K)‖ < ‖sample a (cutoff K)‖ + margin K

theorem pass_iff {χ : ClassCharacter K} (ha : Same a (coefficient χ)) :
    Pass K a ↔ χ = 1 := by
  rw [Pass, (ideal_counts K).sample_eq, ha.sample_eq]
  exact sample_iff le_rfl χ

section Weights

variable {w : IntegralIdeal K →* ℂ}

def Principal (w : IntegralIdeal K →* ℂ) : Prop :=
  ∀ I : IntegralIdeal K, (I : Ideal (𝓞 K)).IsPrincipal → w I = 1

def byNorm (w : IntegralIdeal K →* ℂ) (n : ℕ) : ℂ :=
  ∑ I ∈ fiber K n, w I

theorem Principal.on_one (hw : Principal w) {I : IntegralIdeal K}
    (hI : ClassGroup.mk0 I = 1) : w I = 1 :=
  hw I ((ClassGroup.mk0_eq_one_iff I.property).mp hI)

/-- Multiply both ideals by the same representative of the inverse
class. Principal normalization forces the common factor to be nonzero. -/
theorem Principal.congr (hw : Principal w) {I J : IntegralIdeal K}
    (hIJ : ClassGroup.mk0 I = ClassGroup.mk0 J) : w I = w J := by
  obtain ⟨A, hA⟩ := ClassGroup.mk0_surjective (ClassGroup.mk0 J)⁻¹
  have hI : w I * w A = 1 := by
    rw [← map_mul]
    apply hw.on_one
    rw [map_mul, hIJ, hA, mul_inv_cancel]
  have hJ : w J * w A = 1 := by
    rw [← map_mul]
    apply hw.on_one
    rw [map_mul, hA, mul_inv_cancel]
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hJ) (hI.trans hJ.symm)

theorem Principal.descend (hw : Principal w) :
    ∃ χ : ClassCharacter K, ∀ I : IntegralIdeal K, χ (ClassGroup.mk0 I) = w I := by
  let rep (C : ClassGroup (𝓞 K)) : IntegralIdeal K :=
    Classical.choose (ClassGroup.mk0_surjective C)
  have hr (C : ClassGroup (𝓞 K)) : ClassGroup.mk0 (rep C) = C :=
    Classical.choose_spec (ClassGroup.mk0_surjective C)
  let χ : ClassCharacter K := {
    toFun := fun C => w (rep C)
    map_one' := hw.on_one (hr 1)
    map_mul' := by
      intro C D
      change w (rep (C * D)) = w (rep C) * w (rep D)
      rw [← map_mul]
      apply hw.congr
      rw [map_mul, hr, hr, hr]
  }
  exact ⟨χ, fun I => hw.congr (hr (ClassGroup.mk0 I))⟩

theorem Principal.coefficients (hw : Principal w) (ha : Same a (byNorm w)) :
    ∃ χ : ClassCharacter K, Same a (coefficient χ) ∧
      ∀ I : IntegralIdeal K, χ (ClassGroup.mk0 I) = w I := by
  obtain ⟨χ, hχ⟩ := hw.descend
  refine ⟨χ, ?_, hχ⟩
  intro n hn
  rw [ha n hn, byNorm, coefficient]
  exact Finset.sum_congr rfl fun I _ => (hχ I).symm

theorem member_iff_weights (K : Type) [Field K] [NumberField K] (a : ℕ → ℂ) :
    Member K a ↔ ∃ w : IntegralIdeal K →* ℂ, Principal w ∧ Same a (byNorm w) := by
  constructor
  · rintro ⟨χ, hχ⟩
    refine ⟨χ.comp ClassGroup.mk0, ?_, hχ⟩
    intro I hI
    change χ (ClassGroup.mk0 I) = 1
    have he : ClassGroup.mk0 I = 1 := (ClassGroup.mk0_eq_one_iff I.property).mpr hI
    rw [he, map_one]
  · rintro ⟨w, hw, ha⟩
    obtain ⟨χ, hc, _⟩ := hw.coefficients ha
    exact ⟨χ, hc⟩

theorem weights_iff (hw : Principal w) (ha : Same a (byNorm w)) :
    Pass K a ↔ ∀ I : IntegralIdeal K, w I = 1 := by
  obtain ⟨χ, hc, he⟩ := hw.coefficients ha
  rw [pass_iff hc]
  constructor
  · rintro rfl I
    exact (he I).symm
  · intro h
    apply MonoidHom.ext
    intro C
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective C
    exact (he I).trans (h I)

theorem pass_of_classNumber_one (h : classNumber K = 1) (ha : Member K a) : Pass K a := by
  obtain ⟨χ, hc⟩ := ha
  obtain ⟨C, hC⟩ := Fintype.card_eq_one_iff.mp
    (show Fintype.card (ClassGroup (𝓞 K)) = 1 from h)
  apply (pass_iff hc).mpr
  apply MonoidHom.ext
  intro D
  change χ D = 1
  rw [(hC D).trans (hC 1).symm, map_one]

end Weights

/-- Certified readings for both data sets. The strict comparison accounts
for both error radii and is valid already at the first cutoff. -/
theorem pass_of_errors {x y : ℂ} {ex ey : ℝ}
    (hx : ‖x - sample a (cutoff K)‖ ≤ ex)
    (hy : ‖y - sample (WX01.idealCounts K) (cutoff K)‖ ≤ ey)
    (ht : ‖y‖ + ey + ex < ‖x‖ + margin K) : Pass K a := by
  have h := certified_lower (x := sample (WX01.idealCounts K) (cutoff K)) (y := y)
    (e := ey) (by rwa [norm_sub_rev])
  unfold Pass
  linarith [certified_lower hx]

theorem checked_iff (K : Type) [Field K] [NumberField K] (a : ℕ → ℂ) :
    Member K a ∧ Pass K a ↔ Same a (WX01.idealCounts K) := by
  constructor
  · rintro ⟨⟨χ, ha⟩, ht⟩
    have hχ := (pass_iff ha).mp ht
    subst χ
    exact fun n hn => (ha n hn).trans (ideal_counts K n hn).symm
  · intro h
    have ha : Same a (coefficient (1 : ClassCharacter K)) :=
      fun n hn => (h n hn).trans (ideal_counts K n hn)
    exact ⟨⟨1, ha⟩, (pass_iff ha).mpr rfl⟩

/-- On a class series, the same test can instead use the complete
standard value at 2. This need not be the raw supplied strip value. -/
theorem pass_iff_two {V : ℂ → ℂ} (ha : Member K a)
    (hV : LSeriesHasSum a 2 (V 2)) :
    Pass K a ↔ ‖dedekindZeta K 2‖ < ‖V 2‖ + margin K := by
  obtain ⟨χ, hc⟩ := ha
  have h : V 2 = series χ 2 := hV.LSeries_eq.symm.trans
    (hc.expansion (show 1 < (2 : ℂ).re by norm_num)).LSeries_eq
  rw [h, pass_iff hc, full_iff]

/-- Force the actual BX-16 product field with a list of length one. -/
theorem singleton_test (ha : Member K a) (ht : Pass K a) :
    WX01.FiniteSample.Passes
      (WX01.idealCounts K - WX01.productCoeffs 1 (fun _ => a)) := by
  have he := (checked_iff K a).mp ⟨ha, ht⟩
  have h : Same a (coefficient (1 : ClassCharacter K)) :=
    fun n hn => (he n hn).trans (ideal_counts K n hn)
  have hc (s : ℂ) (hs : 1 < s.re) :
      LSeriesHasSum (WX01.productCoeffs 1 (fun _ => a)) s (series (1 : ClassCharacter K) s) := by
    simpa only [Fin.prod_univ_one] using
      (WX01.product_series (n := 1) (fun _ => a) (fun _ => series (1 : ClassCharacter K))
        (s := s) (fun _ => h.expansion hs))
  have hz : ∀ n : ℕ, n ≠ 0 →
      (WX01.idealCounts K - WX01.productCoeffs 1 (fun _ => a)) n = 0 := by
    intro n hn
    rw [Pi.sub_apply, sub_eq_zero]
    exact (ideal_counts K n hn).trans (coefficient_unique _ hc hn).symm
  unfold WX01.FiniteSample.Passes
  refine Eventually.frequently ((eventually_gt_atTop 0).mono fun N hN => ⟨hN, ?_⟩)
  rw [WX01.FiniteSample.value_zero hz, norm_zero, WX01.FiniteSample.tolerance]
  positivity

#print axioms ideal_counts
#print axioms pass_iff
#print axioms Principal.descend
#print axioms member_iff_weights
#print axioms weights_iff
#print axioms pass_of_classNumber_one
#print axioms pass_of_errors
#print axioms checked_iff
#print axioms pass_iff_two
#print axioms singleton_test

end Secondgen.Admission.OddURH.WX02.ClassTest

end
