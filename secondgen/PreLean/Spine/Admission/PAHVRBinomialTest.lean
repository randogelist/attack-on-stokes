import PreLean.Spine.Admission.PAHVRBinomialFinite
import PreLean.Spine.Admission.PAHVRExplicitInput

/-!
# A finite inequality for every fixed rational polynomial

A nonrelation eventually passes because the right hand side dominates on
the 2^N scale. A singular relation also passes, since its exact response is
zero. A transverse relation eventually fails at every stage.
-/

noncomputable section

namespace Secondgen.Admission
open Filter
open scoped Topology

/-- At stage N, use the same input for the value and every partial. -/
def AHVRBinomialTest (X : ℕ → Index → ℂ) (p : Poly) (N : ℕ) : Prop :=
  ‖ahvrFiniteBinomial X p.vars p N‖ ≤ 1 + (2 : ℝ) ^ N * ‖MvPolynomial.aeval (X N) p‖

/-- Both sides of the test use explicit finite arithmetic sums. -/
def AHVRFiniteInequality : Prop :=
  ∀ p : Poly, ∃ᶠ N in atTop, AHVRBinomialTest ahvrExplicitInput p N

theorem ahvrBinomial_norm_atTop (I : Finset Index) (p : Poly)
    (hg : ∃ i ∈ I, gradient p i ≠ 0) :
    Tendsto (fun N => ‖ahvrBinomial I p N‖) atTop atTop := by
  obtain ⟨k, _, hk, ht⟩ := ahvrBinomial_growth I p hg
  have ha : 1 < 1 + point k := lt_add_of_pos_right _ (by unfold point; positivity)
  have he := ht.norm.pos_mul_atTop (norm_pos_iff.mpr hk) (tendsto_pow_atTop_atTop_of_one_lt ha)
  refine he.congr' ?_
  filter_upwards with N
  rw [norm_div, norm_pow, Complex.norm_of_nonneg (zero_lt_one.trans ha).le,
    div_mul_cancel₀ _ (pow_ne_zero N (zero_lt_one.trans ha).ne')]

variable {X : ℕ → Index → ℂ}
  (hX : ∀ i, Tendsto (fun N : ℕ => (2 : ℝ) ^ N * ‖X N i - zetaJet i‖) atTop (𝓝 0))

include hX

theorem ahvrBinomialTest_of_nonrelation (p : Poly) (hp : ¬ Relation p) :
    ∀ᶠ N in atTop, AHVRBinomialTest X p N := by
  have hv : Tendsto (fun N => MvPolynomial.aeval (X N) p) atTop (𝓝 (evalP p)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) (ahvr_approx_eval hX p)
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ one_le_two)
  have hb : Tendsto (fun N : ℕ => ‖ahvrFiniteBinomial X p.vars p N‖ / (2 : ℝ) ^ N)
      atTop (𝓝 0) := by
    simpa only [norm_zero, norm_div, norm_pow, Complex.norm_two] using
      (ahvrFiniteBinomial_div_two_pow hX p.vars p).norm
  have hpos : 0 < ‖evalP p‖ := norm_pos_iff.mpr (fun he => hp ((relation_iff_eval_eq_zero p).mpr he))
  filter_upwards [hb.eventually_lt hv.norm hpos] with N hN
  unfold AHVRBinomialTest
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  rw [mul_comm]
  exact ((div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ N)).mp hN).le

theorem ahvrBinomialTest_of_zero_gradient (p : Poly) (hg : ∀ i ∈ p.vars, gradient p i = 0) :
    ∀ᶠ N in atTop, AHVRBinomialTest X p N := by
  have hz (N : ℕ) : ahvrBinomial p.vars p N = 0 := by
    unfold ahvrBinomial
    apply Finset.sum_eq_zero
    intro r _
    rw [ahvrResponseSeq_eq, PFunctional]
    exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i hi => by rw [hg i hi, zero_mul])
  have ht := (ahvrFiniteBinomial_error hX p.vars p).norm
  simp only [hz, sub_zero, norm_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with N hN
  unfold AHVRBinomialTest
  exact (le_of_lt hN).trans (le_add_of_nonneg_right (by positivity))

theorem ahvrBinomialTest_fails (p : Poly) (hp : Relation p)
    (hg : ∃ i ∈ p.vars, gradient p i ≠ 0) :
    ∀ᶠ N in atTop, ¬ AHVRBinomialTest X p N := by
  have hv := ahvr_approx_eval hX p
  rw [(relation_iff_eval_eq_zero p).mp hp] at hv
  simp only [sub_zero] at hv
  have he := (ahvrFiniteBinomial_error hX p.vars p).norm
  rw [norm_zero] at he
  filter_upwards [(ahvrBinomial_norm_atTop p.vars p hg).eventually_gt_atTop 3,
    he.eventually (gt_mem_nhds zero_lt_one), hv.eventually (gt_mem_nhds zero_lt_one)]
      with N hbig herr hval
  intro hpass
  unfold AHVRBinomialTest at hpass
  change ‖ahvrFiniteBinomial X p.vars p N - ahvrBinomial p.vars p N‖ < 1 at herr
  change (2 : ℝ) ^ N * ‖MvPolynomial.aeval (X N) p‖ < 1 at hval
  have h := norm_sub_le (ahvrFiniteBinomial X p.vars p N)
    (ahvrFiniteBinomial X p.vars p N - ahvrBinomial p.vars p N)
  rw [sub_sub_cancel] at h
  linarith

/-- The input accuracy is pointwise in the jet index. The test only has
to succeed at arbitrarily late stages, which may depend on p. -/
theorem ahvrBinomialTest_frequently_iff (p : Poly) :
    (∃ᶠ N in atTop, AHVRBinomialTest X p N) ↔
      (Relation p → ∀ i ∈ p.vars, gradient p i = 0) := by
  constructor
  · intro h hp i hi
    by_contra hne
    exact h (ahvrBinomialTest_fails hX p hp ⟨i, hi, hne⟩)
  · intro h
    by_cases hp : Relation p
    · exact (ahvrBinomialTest_of_zero_gradient hX p (h hp)).frequently
    · exact (ahvrBinomialTest_of_nonrelation hX p hp).frequently

end Secondgen.Admission
