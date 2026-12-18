import PreLean.Spine.Admission.PAHVRLeading
import PreLean.Spine.Admission.PAHVRSampling

/-!
# The first surviving prime power controls the late spectral responses

The nonzero threshold here depends on the individual polynomial. A single
fixed scalar test need not separate the full coordinate space.
-/
noncomputable section

namespace Secondgen.Admission
open Filter
open scoped Topology

/-- The arithmetic and spectral descriptions of the same scalar sequence. -/
def ahvrResponseSeq (I : Finset Index) (p : Poly) (r : ℕ) : ℂ :=
  ahvrSpectralResponse I p (ahvrSampleShift r)

theorem ahvrResponseSeq_eq (I : Finset Index) (p : Poly) (r : ℕ) :
    ahvrResponseSeq I p r = PFunctional I p (ahvrTangent (ahvrEven r)) := by
  rw [ahvrResponseSeq, ahvr_spectral_eq_moment _ _ _ (ahvrSampleShift_nonneg _),
    ahvrSampleShift, Complex.ofReal_natCast, ahvrEven]

private theorem exists_mangoldtBeta_ne_zero (I : Finset Index) (p : Poly)
    (hg : ∃ i ∈ I, gradient p i ≠ 0) : ∃ n, mangoldtBeta I p n ≠ 0 := by
  by_contra! h
  obtain ⟨i, hi, hne⟩ := hg
  apply hne
  refine (ahvr_even_vanishing_iff I p).mp ?_ i hi
  intro r
  rw [← (ahvr_even_hasSum I p (r + 1)).tsum_eq]
  simp only [h, zero_mul, tsum_zero]

/-- At the least surviving prime power k+1, the normalized responses converge
to the exact weighted atom. -/
theorem exists_ahvr_leading_prime_power (I : Finset Index) (p : Poly)
    (hg : ∃ i ∈ I, gradient p i ≠ 0) :
    ∃ k : ℕ, IsPrimePow (k + 1) ∧ (∀ n, n < k → mangoldtBeta I p n = 0) ∧
      mangoldtBeta I p k ≠ 0 ∧
      Tendsto (fun r : ℕ => ahvrResponseSeq I p r / (point k : ℂ) ^ r)
        atTop (𝓝 (mangoldtBeta I p k)) := by
  classical
  have he := exists_mangoldtBeta_ne_zero I p hg
  let k := Nat.find he
  have hk : mangoldtBeta I p k ≠ 0 := Nat.find_spec he
  have hmin : ∀ n, n < k → mangoldtBeta I p n = 0 :=
    fun _ hn => not_ne_iff.mp (Nat.find_min he hn)
  have hp : IsPrimePow (k + 1) := by
    apply ArithmeticFunction.vonMangoldt_ne_zero_iff.mp
    intro hz
    exact hk (by rw [mangoldtBeta, hz, Complex.ofReal_zero, zero_mul])
  have hb : Summable (fun n => ‖mangoldtBeta I p n‖) := by
    apply summable_norm_iff.mpr
    simpa only [pow_zero, mul_one] using (ahvr_even_hasSum I p 0).summable
  refine ⟨k, hp, hmin, hk, ?_⟩
  apply (gp_leading_limit _ hb k hmin).congr'
  filter_upwards with r
  rw [ahvrResponseSeq_eq, (ahvr_even_hasSum I p r).tsum_eq]

theorem ahvr_eventually_nonzero (I : Finset Index) (p : Poly)
    (hg : ∃ i ∈ I, gradient p i ≠ 0) :
    ∀ᶠ r in atTop, ahvrResponseSeq I p r ≠ 0 := by
  obtain ⟨k, _, _, hk, ht⟩ := exists_ahvr_leading_prime_power I p hg
  filter_upwards [ht.eventually_ne hk] with r hr
  intro hz
  exact hr (by rw [hz, zero_div])

/-- The consecutive ratio identifies the location of the leading atom. -/
theorem exists_ahvr_ratio_limit (I : Finset Index) (p : Poly)
    (hg : ∃ i ∈ I, gradient p i ≠ 0) :
    ∃ k : ℕ, IsPrimePow (k + 1) ∧ mangoldtBeta I p k ≠ 0 ∧
      Tendsto (fun r : ℕ => ahvrResponseSeq I p (r + 1) / ahvrResponseSeq I p r)
        atTop (𝓝 (point k : ℂ)) := by
  obtain ⟨k, hp, _, hk, ht⟩ := exists_ahvr_leading_prime_power I p hg
  have hx : (point k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold point; positivity)
  have h := (((ht.comp (tendsto_add_atTop_nat 1)).div ht hk).mul_const (point k : ℂ))
  rw [div_self hk, one_mul] at h
  refine ⟨k, hp, hk, h.congr' ?_⟩
  filter_upwards [ahvr_eventually_nonzero I p hg] with r hr
  change ((ahvrResponseSeq I p (r + 1) / (point k : ℂ) ^ (r + 1)) /
    (ahvrResponseSeq I p r / (point k : ℂ) ^ r)) * (point k : ℂ) =
      ahvrResponseSeq I p (r + 1) / ahvrResponseSeq I p r
  rw [pow_succ]
  field_simp

/-- Infinitely many exact zeros, even at arbitrarily sparse shifts, suffice. -/
theorem ahvr_frequently_zero_iff (I : Finset Index) (p : Poly) :
    (∃ᶠ r in atTop, ahvrResponseSeq I p r = 0) ↔ ∀ i ∈ I, gradient p i = 0 := by
  constructor
  · intro h i hi
    by_contra hne
    exact h (ahvr_eventually_nonzero I p ⟨i, hi, hne⟩)
  · intro hg
    apply Eventually.frequently
    filter_upwards with r
    rw [ahvrResponseSeq_eq, PFunctional]
    exact Finset.sum_eq_zero fun i hi => by rw [hg i hi, zero_mul]

/-- Even approximate cancellation suffices if it beats every prime-power
scale along arbitrarily late shifts. The shifts may vary with the scale. -/
theorem ahvr_small_subsequence_iff (I : Finset Index) (p : Poly) :
    (∀ k : ℕ, IsPrimePow (k + 1) → ∀ ε : ℝ, 0 < ε →
      ∃ᶠ r in atTop, ‖ahvrResponseSeq I p r / (point k : ℂ) ^ r‖ < ε) ↔
      ∀ i ∈ I, gradient p i = 0 := by
  constructor
  · intro h i hi
    by_contra hne
    obtain ⟨k, hp, _, hk, ht⟩ := exists_ahvr_leading_prime_power I p ⟨i, hi, hne⟩
    have hh := half_pos (norm_pos_iff.mpr hk)
    apply h k hp _ hh
    filter_upwards [ht.norm.eventually (lt_mem_nhds
      (half_lt_self (norm_pos_iff.mpr hk)))] with r hr
    exact not_lt.mpr hr.le
  · intro hg k _ ε hε
    exact ((ahvr_frequently_zero_iff I p).mpr hg).mono fun r hr => by
      rw [hr, zero_div, norm_zero]
      exact hε

end Secondgen.Admission
