import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AnchoredTransfer
import OZDI_asym.LogarithmicDensity
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.Algebraic.Basic

/-!
# A fixed odd value and a positive logarithmic density of auxiliary sites

The numerical density input is explicit. No independence theorem for
the numerical odd-zeta family is used.
-/

noncomputable section

namespace Secondgen.Admission.Anchored

open Filter OZDIAsym.LogarithmicDensity
open scoped Classical

open Polynomial in
/-- Injectivity of evaluation detects the two nonconstant coefficients. -/
theorem free_pair_of_transcendental {y : ℂ} (hy : Transcendental ℚ y) :
    FreePair y (y ^ 2) := by
  intro a b q he
  have hp : C a * X + C b * X ^ 2 = C q := by
    apply (transcendental_iff_injective.mp hy)
    simp only [map_add, map_mul, map_pow, aeval_C, aeval_X]
    exact he
  constructor
  · have h := congrArg (fun p : Polynomial ℚ => p.coeff 1) hp
    simpa [coeff_C_mul_X, coeff_C_mul_X_pow, coeff_C] using h
  · have h := congrArg (fun p : Polynomial ℚ => p.coeff 2) hp
    simpa [coeff_C_mul_X, coeff_C_mul_X_pow, coeff_C] using h

/-- Inclusion beyond any finite prefix suffices for lower logarithmic density. -/
theorem logLower_mono_tail {P Q : ℕ → Prop} (h : ∀ᶠ n in atTop, P n → Q n) :
    logLower P ≤ logLower Q := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  let f (i : ℕ) := weight P i / (i : ℝ)
  let g (i : ℕ) := weight Q i / (i : ℝ)
  let C := (∑ i ∈ Finset.Icc 1 k, f i) - (∑ i ∈ Finset.Icc 1 k, g i)
  have hs (N : ℕ) (hN : k ≤ N) :
      (∑ i ∈ Finset.Icc 1 N, f i) ≤ (∑ i ∈ Finset.Icc 1 N, g i) + C := by
    induction N, hN using Nat.le_induction with
    | base => unfold C; linarith
    | succ N hN ih =>
      have hw : weight P (N + 1) ≤ weight Q (N + 1) := by
        by_cases hp : P (N + 1)
        · simp [weight, hp, hk (N + 1) (by omega) hp]
        · simpa only [weight, if_neg hp] using weight_nonneg Q (N + 1)
      have hd : f (N + 1) ≤ g (N + 1) :=
        div_le_div_of_nonneg_right hw (Nat.cast_nonneg _)
      rw [sum_prefix_step f N, sum_prefix_step g N]
      linarith only [ih, hd]
  have hb (R : ℕ → Prop) : IsBoundedUnder (· ≥ ·) atTop (mean (weight R)) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall (mean_nonneg (weight_nonneg R)))
  unfold logLower
  apply (le_liminf_iff (mean_bdd (weight_le Q)).isCoboundedUnder_ge (hb Q)).mpr
  intro y hy
  obtain ⟨z, hyz, hz⟩ := exists_between hy
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_lt_of_lt_liminf hz (hb P), eventually_ge_atTop k,
    ht.eventually_ge_atTop 1, ht.eventually_ge_atTop (C / (z - y))] with N hzN hN hl hc
  change 1 ≤ Real.log (N : ℝ) at hl
  change C / (z - y) ≤ Real.log (N : ℝ) at hc
  have hl' := zero_lt_one.trans_le hl
  change z < (∑ i ∈ Finset.Icc 1 N, f i) / Real.log N at hzN
  change y < (∑ i ∈ Finset.Icc 1 N, g i) / Real.log N
  apply (lt_div_iff₀ hl').mpr
  linarith only [(lt_div_iff₀ hl').mp hzN, hs N hN, (div_le_iff₀ (sub_pos.mpr hyz)).mp hc]

/-- Either pair must work at the same auxiliary site, with both slopes unchanged. -/
def powerSuccess (k : ℕ) (r s : ℕ → ℚ) (n : ℕ) : Prop :=
  k < n ∧
    (FreePair (mix (Z k) (Z n) (r n)) (mix (Z k) (Z n) (s n)) ∨
     FreePair (mix (Z k) (Z n ^ 2) (r n)) (mix (Z k) (Z n ^ 2) (s n)))

theorem outside_of_powerSuccess {k n : ℕ} {r s : ℕ → ℚ}
    (hrs : ∀ i, k < i → r i ≠ s i) (h : powerSuccess k r s n) :
    OutsideQ (Z k) := by
  have hne := hrs n h.1
  exact h.2.elim (outside_of_mix hne) (outside_of_mix hne)

/-- An irrational fixed value keeps every transcendental auxiliary site beyond k. -/
theorem logLower_good_le_powerSuccess {k : ℕ} {r s : ℕ → ℚ}
    (hrs : ∀ i, k < i → r i ≠ s i) (hk : OutsideQ (Z k)) :
    logLower good ≤ logLower (powerSuccess k r s) := by
  apply logLower_mono_tail
  filter_upwards [eventually_gt_atTop k] with n hn
  intro hg
  have ht : Transcendental ℚ (Z n) := by
    simpa [good, Z, zetaJet] using hg
  exact ⟨hn, (power_mix_iff (hrs n hn) (free_pair_of_transcendental ht)).mp hk⟩

/-- A positive density lower bound forces a witness, even if the means do not converge. -/
theorem exists_of_pos_logLower {P : ℕ → Prop} (hp : 0 < logLower P) : ∃ n, P n := by
  by_contra hn
  have hzero : mean (weight P) = (fun _ : ℕ => (0 : ℝ)) := by
    have hnone (i : ℕ) : ¬ P i := fun hi => hn ⟨i, hi⟩
    funext N
    simp [mean, weight, hnone]
  unfold logLower at hp
  rw [hzero, liminf_const] at hp
  exact (lt_irrefl _ hp)

/-- Equation (4) of ANCHORS.md, with arbitrary unequal rational slopes at each later site. -/
theorem fixed_iff_power_logLower (k : ℕ) (r s : ℕ → ℚ)
    (hrs : ∀ i, k < i → r i ≠ s i) {η : ℝ} (hη : 0 < η) (hg : η ≤ logLower good) :
    OutsideQ (Z k) ↔ η ≤ logLower (powerSuccess k r s) := by
  constructor
  · intro hk
    exact hg.trans (logLower_good_le_powerSuccess hrs hk)
  · intro h
    obtain ⟨n, hn⟩ := exists_of_pos_logLower (hη.trans_le h)
    exact outside_of_powerSuccess hrs hn

/-- Specialization to the project's local half-saving theorem.
The projection and frequency assumptions remain explicit. -/
theorem fixed_iff_power_logLower_half_local (k : ℕ) (r s : ℕ → ℚ)
    (hrs : ∀ i, k < i → r i ≠ s i) {J : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hproj : ∀ᶠ n : ℕ in atTop, halfSites J n →
      1 - ((OZDIAsym.NumericalDensity.sites n).card : ℝ) / n ≤
        J n / ((n : ℝ) * Real.log n) + projectionError n)
    (hfreq : ρ ≤ logLower (halfSites J)) :
    OutsideQ (Z k) ↔ ρ / 2 ≤ logLower (powerSuccess k r s) :=
  fixed_iff_power_logLower k r s hrs (half_pos hρ)
    (OZDI_LOGARITHMIC_DENSITY_half_local hproj hfreq)

#print axioms free_pair_of_transcendental
#print axioms logLower_mono_tail
#print axioms fixed_iff_power_logLower
#print axioms fixed_iff_power_logLower_half_local

end Secondgen.Admission.Anchored

end
