import PreLean.Spine.Admission.PAHVRBRReturn

/-!
# Summability and independence of the centered traces

The rank input is equivalent to existence of a trace schedule. Along
every strictly increasing sequence, a relation gives an absolutely
summable trace. On the chosen schedules a transverse relation would
give a rationally independent tail of that series.
-/

namespace Secondgen.Admission

open Filter

theorem brCentered_mem_oddZetaSpan (j : ℕ) : evalP (brCentered j) ∈ oddZetaSpan := by
  have h1 : (1 : ℂ) ∈ oddZetaSpan :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hz : zetaJet (j, 0) ∈ oddZetaSpan :=
    Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  rw [brCentered, brExtension, map_add, map_mul, evalP, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, MvPolynomial.aeval_C, ← Algebra.smul_def]
  apply oddZetaSpan.add_mem (oddZetaSpan.smul_mem _ hz)
  simpa only [Algebra.smul_def, mul_one] using
    oddZetaSpan.smul_mem (-(8 * 4 ^ j + 1) : ℚ) h1

theorem cx_br_iff_trace_schedule : CX_BR ↔ ∃ k : ℕ → ℕ, BRTraceSchedule k := by
  constructor
  · intro h
    obtain ⟨k, s, _⟩ := h.exists_trace_schedule (fun _ => ⊥) (fun _ => by infer_instance)
      (fun _ => 1) (fun _ => zero_lt_one)
    exact ⟨k, s⟩
  · rintro ⟨k, s⟩ hfin
    let _ : FiniteDimensional ℚ oddZetaSpan := hfin
    let v : ℕ → oddZetaSpan := fun n =>
      ⟨evalP (brCentered (k n)), brCentered_mem_oddZetaSpan (k n)⟩
    have hv : LinearIndependent ℚ v :=
      LinearIndependent.of_comp oddZetaSpan.subtype s.independent
    exact Infinite.not_finite hv.finite

/-- This geometric bound holds even without a rank assumption. -/
theorem brTrace_geometric_bound {p : Poly} (hp : Relation p) {k : ℕ → ℕ}
    (hk : StrictMono k) :
    ∀ᶠ N in atTop, ‖brTrace k p N‖ ≤ (8 / 9 : ℝ) ^ N := by
  have ht := ((brCentered_third_term.comp hk.tendsto_atTop).mul
    (ahvrBinomial_div_two_pow p.vars p)).norm
  rw [mul_zero, norm_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with N hN
  change ‖evalP (brCentered (k N)) / (4 / 9 : ℂ) ^ (k N) *
    (brExact p N / (2 : ℂ) ^ N)‖ < 1 at hN
  rw [div_mul_div_comm, ← brTrace_of_relation hp, norm_div, norm_mul, norm_pow,
    norm_pow, norm_div, Complex.norm_ofNat, Complex.norm_ofNat, Complex.norm_ofNat] at hN
  rw [div_lt_iff₀ (by positivity), one_mul] at hN
  refine hN.le.trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one
    (by norm_num : (0 : ℝ) ≤ 4 / 9) (by norm_num) (show N ≤ k N from hk.id_le N))
    (by positivity : 0 ≤ (2 : ℝ) ^ N)).trans ?_
  rw [← mul_pow, show (4 / 9 : ℝ) * 2 = 8 / 9 by norm_num]

theorem brTrace_summable_iff (p : Poly) {k : ℕ → ℕ} (hk : StrictMono k) :
    Summable (brTrace k p) ↔ Relation p := by
  constructor
  · intro ht
    exact (brTrace_zero_iff p k (Eventually.of_forall fun N => hk.id_le N)).mp
      ht.tendsto_atTop_zero
  · intro hp
    exact Summable.of_norm_bounded_eventually_nat
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 8 / 9) (by norm_num))
      (brTrace_geometric_bound hp hk)

/-- The only possible obstruction is an absolutely summable trace with
a rationally independent tail. The condition quantifies over all p. -/
theorem BRTraceSchedule.algebraicIndependent_iff_no_summable_independent_tail
    {k : ℕ → ℕ} (s : BRTraceSchedule k) :
    AlgebraicIndependent ℚ zetaJet ↔
      ∀ p : Poly, Summable (brTrace k p) →
        ∀ L : ℕ, ¬ LinearIndependent ℚ (fun n : ℕ => brTrace k p (L + n)) := by
  constructor
  · intro ha p ht L hi
    have hp := (brTrace_summable_iff p s.strictMono).mp ht
    apply hi.ne_zero 0
    rw [brTrace_of_relation hp, relation_zero_of_independent ha hp, brExact_zero, mul_zero]
  · intro h
    by_contra hd
    obtain ⟨p, hp, _, _, ⟨i, hi⟩, hg⟩ := exists_minimal_transverse_relation hd
    obtain ⟨L, hl⟩ := s.independent_tail hp ⟨i, hi, hg i hi⟩
    exact h p ((brTrace_summable_iff p s.strictMono).mpr hp) L hl

end Secondgen.Admission
