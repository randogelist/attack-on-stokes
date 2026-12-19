import PreLean.Spine.Admission.PAHVRPNT

/-!
# One centered finite reading and the order-one obstruction

Standalone B-Tier source candidate for the secondgen import path at
a4f8c9c8eb8955ba45bf17e37a307bed1b13e839. No native build is claimed.
The GP tensor estimates and the RR field statements are in the companion TXT.
The declarations here use the polynomial, jet and binomial objects of the
import directly. The universal finite inequality is a conclusion of an
equivalence and remains open.
-/

noncomputable section

namespace Secondgen.Admission.TaylorBridge

open Filter MvPolynomial
open scoped Topology

/-- Both cutoffs and the index of the centered factor use the same stage. -/
def reading (p : Poly) (N : ℕ) : ℂ :=
  brRead (brCentered N * p) N

def scaled (p : Poly) (N : ℕ) : ℂ :=
  reading p N / (4 / 9 : ℂ) ^ N

/-- Pass outside the interval ((4/9)^N, 1] for the norm of the reading. -/
def outsideBand (p : Poly) (N : ℕ) : Prop :=
  1 < ‖reading p N‖ ∨ ‖scaled p N‖ ≤ 1

/-- A fixed polynomial inherits the stronger input accuracy at base four.
This is the polynomial induction from PAHVRApprox with the stronger base. -/
private theorem fourEval (p : Poly) :
    Tendsto (fun n : ℕ => (4 : ℂ)^n * (aeval (ahvrExplicitInput n) p - evalP p))
      atTop (𝓝 0) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [evalP, aeval_C, sub_self, mul_zero]
    exact tendsto_const_nhds
  | add p q hp hq =>
    have h := hp.add hq
    rw [add_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [evalP, map_add]
    ring
  | mul_X p i hp =>
    have hx : Tendsto (fun n => ahvrExplicitInput n i) atTop (𝓝 (zetaJet i)) := by
      simpa only [evalP, aeval_X] using brRead_eval_limit (X i)
    have hi : Tendsto (fun n : ℕ => (4 : ℂ)^n * (ahvrExplicitInput n i - zetaJet i))
        atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [norm_mul, norm_pow, Complex.norm_ofNat] using ahvrExplicitInput_four_accuracy i
    have h := (hp.mul hx).add (hi.const_mul (evalP p))
    rw [zero_mul, mul_zero, add_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [evalP, map_mul, aeval_X]
    ring

/-- The extra product-rule term is negligible even after division by
(4/9)^N. The exact geometric factor is (5/4)/(4*(4/9)) = 45/64. -/
private theorem crossTerm (p : Poly) (hp : Relation p) :
    Tendsto (fun N => aeval (ahvrExplicitInput N) p * brRead (brCentered N) N /
      (4 / 9 : ℂ)^N) atTop (𝓝 0) := by
  have hv := fourEval p
  simp only [(relation_iff_eval_eq_zero p).mp hp, sub_zero] at hv
  have hc : Tendsto (fun N => brRead (brCentered N) N / (5 / 4 : ℂ)^N)
      atTop (𝓝 (Real.log 2 : ℂ)) := by
    simpa only [id_eq, evalP, mul_one, map_one] using
      brRead_diagonal_limit 1 id (Eventually.of_forall fun _ => le_rfl)
  have hg := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (by norm_num [norm_div, Complex.norm_ofNat] : ‖(45 / 64 : ℂ)‖ < 1)
  have ht := (hv.mul hc).mul hg
  rw [zero_mul, zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards with N
  have h4 : (4 : ℂ)^N ≠ 0 := pow_ne_zero N (by norm_num)
  have h5 : (5 / 4 : ℂ)^N ≠ 0 := pow_ne_zero N (by norm_num)
  have h9 : (4 / 9 : ℂ)^N ≠ 0 := pow_ne_zero N (by norm_num)
  have hpow : (45 / 64 : ℂ)^N =
      (5 / 4 : ℂ)^N / ((4 : ℂ)^N * (4 / 9 : ℂ)^N) := by
    rw [← mul_pow, ← div_pow]
    norm_num
  rw [hpow]
  field_simp <;> ring

/-- On any relation the scaled diagonal agrees to absolute o(1) with
the same exact binomial response as the new divided difference. -/
theorem scaled_error (p : Poly) (hp : Relation p) :
    Tendsto (fun N => scaled p N - (8 / 27 : ℂ) * brExact p N) atTop (𝓝 0) := by
  have hj := (brDifferenceJet_limit id (Eventually.of_forall fun _ => le_rfl)).mul
    (brRead_div_five_four p)
  have he : Tendsto (fun N => brRead p N - brExact p N) atTop (𝓝 0) :=
    ahvrFiniteBinomial_error ahvrExplicitInput_accuracy p.vars p
  have ht := (hj.add (crossTerm p hp)).add (he.const_mul (8 / 27 : ℂ))
  simp only [id_eq, zero_mul, mul_zero, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards with N
  have hm : reading p N =
      aeval (ahvrExplicitInput N) (brCentered N) * brRead p N +
      aeval (ahvrExplicitInput N) p * brRead (brCentered N) N :=
    ahvrFiniteBinomial_mul_vars _ _ _ _
  have hcancel (b c : ℂ) : (5 / 4 : ℂ)^N * b * (c / (5 / 4 : ℂ)^N) = b * c := by
    rw [mul_comm _ b, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero N (by norm_num))]
  rw [hcancel, scaled, hm]
  ring

/-- The comparison does not require the two schedules to be adjacent. -/
theorem scaled_sub_difference (p : Poly) (hp : Relation p) (k l : ℕ → ℕ)
    (hk : ∀ᶠ N in atTop, N ≤ k N) (hl : ∀ᶠ N in atTop, k N < l N) :
    Tendsto (fun N => scaled p N - brDifference p k l N) atTop (𝓝 0) := by
  have ht := (scaled_error p hp).sub (brDifference_relation_error p k l hk hl hp)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards with N
  ring

/-- The newly checked paired tail limit transfers to a single diagonal
reading for a relation. The subtracted prefix uses the exact gradient. -/
theorem scaled_tail_limit (p : Poly) (hp : Relation p) (M : ℕ) :
    Tendsto (fun N => (scaled p N - (8 / 27 : ℂ) * brPrefix p M N) /
      ((1 + point M : ℝ) : ℂ)^N) atTop (𝓝 ((8 / 27 : ℂ) * mangoldtBeta p.vars p M)) := by
  have hk : ∀ᶠ N : ℕ in atTop, N ≤ id N := Eventually.of_forall fun _ => le_rfl
  have hl : ∀ᶠ N : ℕ in atTop, id N < Nat.succ N := Eventually.of_forall Nat.lt_succ_self
  have ha : 1 < 1 + point M := lt_add_of_pos_right _ (by unfold point; positivity)
  have he := scaled_sub_difference p hp id Nat.succ hk hl
  have hd : Tendsto (fun N => (scaled p N - brDifference p id Nat.succ N) /
      ((1 + point M : ℝ) : ℂ)^N) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_div, norm_pow, Complex.norm_of_nonneg (zero_lt_one.trans ha).le] using
      he.norm.div_atTop (tendsto_pow_atTop_atTop_of_one_lt ha)
  have ht := hd.add (brDifference_tail_limit p id Nat.succ hk hl hp M)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards with N
  ring

/-- The single reading retains the leading prime power and its amplitude. -/
theorem scaled_leading (p : Poly) (hp : Relation p)
    (hg : ∃ i ∈ p.vars, gradient p i ≠ 0) :
    ∃ m : ℕ, IsPrimePow (m + 1) ∧ mangoldtBeta p.vars p m ≠ 0 ∧
      Tendsto (fun N => scaled p N / ((1 + point m : ℝ) : ℂ)^N)
        atTop (𝓝 ((8 / 27 : ℂ) * mangoldtBeta p.vars p m)) := by
  obtain ⟨m, hm, hb, ht⟩ := ahvrBinomial_growth p.vars p hg
  have ha : 1 < 1 + point m := lt_add_of_pos_right _ (by unfold point; positivity)
  have hd : Tendsto (fun N => (scaled p N - (8 / 27 : ℂ) * brExact p N) /
      ((1 + point m : ℝ) : ℂ)^N) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_div, norm_pow, Complex.norm_of_nonneg (zero_lt_one.trans ha).le] using
      (scaled_error p hp).norm.div_atTop (tendsto_pow_atTop_atTop_of_one_lt ha)
  refine ⟨m, hm, hb, ?_⟩
  have hx := hd.add (ht.const_mul (8 / 27 : ℂ))
  rw [zero_add] at hx
  refine hx.congr' ?_
  filter_upwards with N
  unfold brExact
  ring

/-- Reuse the ratio theorem from the paired-reading source on the diagonal. -/
theorem scaled_recovered (p : Poly) (hp : Relation p)
    (hg : ∃ i ∈ p.vars, gradient p i ≠ 0) :
    ∃ m : ℕ, IsPrimePow (m + 1) ∧
      Tendsto (fun N => scaled p (N + 1) / scaled p N)
        atTop (𝓝 ((1 + point m : ℝ) : ℂ)) ∧
      Tendsto (fun N => Real.sqrt ((‖scaled p (N + 1) / scaled p N‖ - 1)⁻¹))
        atTop (𝓝 ((m + 1 : ℕ) : ℝ)) := by
  obtain ⟨m, hm, hb, ht⟩ := scaled_leading p hp hg
  have hc := mul_ne_zero (by norm_num : (8 / 27 : ℂ) ≠ 0) hb
  obtain ⟨_, hr, hq, _⟩ := brRatio_and_rate (u := scaled p) (m := m) hc ht
  exact ⟨m, hm, hr, hq⟩

private theorem scaled_large (p : Poly) (hp : Relation p)
    (hg : ∃ i ∈ p.vars, gradient p i ≠ 0) :
    Tendsto (fun N => ‖scaled p N‖) atTop atTop := by
  obtain ⟨m, _, hb, ht⟩ := scaled_leading p hp hg
  have ha : 1 < 1 + point m := lt_add_of_pos_right _ (by unfold point; positivity)
  have hc := mul_ne_zero (by norm_num : (8 / 27 : ℂ) ≠ 0) hb
  have he := ht.norm.pos_mul_atTop (norm_pos_iff.mpr hc) (tendsto_pow_atTop_atTop_of_one_lt ha)
  refine he.congr' ?_
  filter_upwards with N
  rw [norm_div, norm_pow, Complex.norm_of_nonneg (zero_lt_one.trans ha).le,
    div_mul_cancel₀ _ (pow_ne_zero N (zero_lt_one.trans ha).ne')]

private theorem exact_zero (p : Poly) (hg : ∀ i ∈ p.vars, gradient p i = 0) (N : ℕ) :
    brExact p N = 0 := by
  unfold brExact ahvrBinomial
  apply Finset.sum_eq_zero
  intro r _
  rw [ahvrResponseSeq_eq, PFunctional]
  exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i hi => by rw [hg i hi, zero_mul])

/-- Agreement at the very same stage for every sufficiently large N.
The starting stage may depend on p. -/
theorem outsideBand_eventually_iff (p : Poly) :
    ∀ᶠ N in atTop, (outsideBand p N ↔ AHVRBinomialTest ahvrExplicitInput p N) := by
  by_cases hp : Relation p
  · by_cases hg : ∀ i ∈ p.vars, gradient p i = 0
    · have ht := (scaled_error p hp).norm
      simp only [exact_zero p hg, mul_zero, sub_zero, norm_zero] at ht
      filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),
        ahvrBinomialTest_eventually_iff p] with N hN htest
      exact iff_of_true (Or.inr (le_of_lt hN)) (htest.mpr (fun _ => hg))
    · have hn : ∃ i ∈ p.vars, gradient p i ≠ 0 := by
        by_contra! h
        exact hg h
      filter_upwards [(scaled_large p hp hn).eventually_gt_atTop 1,
        brRead_diagonal_test p, ahvrBinomialTest_eventually_iff p] with N hN hd htest
      refine iff_of_false ?_ (fun h => hg (htest.mp h hp))
      rintro (hb | hb)
      · exact (hd N le_rfl).mp hb hp
      · exact (not_le_of_gt hN) hb
  · filter_upwards [brRead_diagonal_test p, ahvrBinomialTest_eventually_iff p] with N hd htest
    exact iff_of_true (Or.inl ((hd N le_rfl).mpr hp)) (htest.mpr (fun h => (hp h).elim))

theorem outsideBand_frequently_iff (p : Poly) :
    (∃ᶠ N in atTop, outsideBand p N) ↔
      (∃ᶠ N in atTop, AHVRBinomialTest ahvrExplicitInput p N) := by
  constructor
  · intro h
    exact (h.and_eventually (outsideBand_eventually_iff p)).mono fun _ ht => ht.2.mp ht.1
  · intro h
    exact (h.and_eventually (outsideBand_eventually_iff p)).mono fun _ ht => ht.2.mpr ht.1

theorem algebraicIndependent_iff_outsideBand :
    AlgebraicIndependent ℚ zetaJet ↔ ∀ p : Poly, ∃ᶠ N in atTop, outsideBand p N := by
  rw [algebraicIndependent_iff_ahvr_finite_inequality]
  unfold AHVRFiniteInequality
  exact forall_congr' fun p => (outsideBand_frequently_iff p).symm

/-- On any strictly increasing schedule, a summable trace must be identically
zero precisely when the original test succeeds cofinally for this p. -/
theorem outsideBand_iff_trace_zero (p : Poly) {k : ℕ → ℕ} (hk : StrictMono k) :
    (∃ᶠ N in atTop, outsideBand p N) ↔
      (Summable (brTrace k p) → ∀ N, brTrace k p N = 0) := by
  rw [outsideBand_frequently_iff, ahvrBinomialTest_frequently_iff ahvrExplicitInput_accuracy,
    brTrace_summable_iff p hk]
  constructor
  · intro h hp N
    rw [brTrace_of_relation hp, exact_zero p (h hp), mul_zero]
  · intro h hp i hi
    by_contra hne
    obtain ⟨m, _, hb, ht⟩ := brTrace_leading hp ⟨i, hi, hne⟩ hk
    have hc := mul_ne_zero (by norm_num : (8 / 27 : ℂ) ≠ 0) hb
    obtain ⟨N, hN⟩ := (ht.eventually_ne hc).exists
    apply hN
    simp only [h hp N, zero_div]

/-- BR rational return is pointwise once a trace schedule has been supplied.
Existence of such a schedule is equivalent to CX_BR in the import. -/
theorem outsideBand_iff_return (p : Poly) {k : ℕ → ℕ} (s : BRTraceSchedule k) :
    (∃ᶠ N in atTop, outsideBand p N) ↔
      (Summable (brTrace k p) →
        ∃ᶠ N in atTop, brTrace k p N ∈ brPast (brTrace k p) N) := by
  constructor
  · intro h ht
    have hz := (outsideBand_iff_trace_zero p s.strictMono).mp h ht
    apply Eventually.frequently
    filter_upwards with N
    rw [hz N]
    exact Submodule.zero_mem _
  · intro h
    rw [outsideBand_frequently_iff, ahvrBinomialTest_frequently_iff ahvrExplicitInput_accuracy]
    intro hp i hi
    by_contra hne
    exact h ((brTrace_summable_iff p s.strictMono).mpr hp)
      (s.eventually_outside hp ⟨i, hi, hne⟩)

end Secondgen.Admission.TaylorBridge
