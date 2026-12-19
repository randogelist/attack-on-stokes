import PreLean.Spine.Admission.PAHVRBRDiagonal

/-!
# A uniform finite test using only binomial responses

The threshold is fixed. For each polynomial one stage threshold works for
all later odd value indices at once. The result uses no test of exact
vanishing at the jets as an input.
-/

namespace Secondgen.Admission

open Filter
open scoped Topology

/-- If every choice along the tail eventually works, the threshold is
uniform over the entire tail of indices at each sufficiently late stage. -/
private theorem eventually_all_tail {P : ℕ → ℕ → Prop}
    (h : ∀ k : ℕ → ℕ, (∀ᶠ N in atTop, N ≤ k N) → ∀ᶠ N in atTop, P N (k N)) :
    ∀ᶠ N in atTop, ∀ j ≥ N, P N j := by
  classical
  have hex (N : ℕ) : ∃ j ≥ N, P N j → ∀ i ≥ N, P N i := by
    by_cases hn : ∀ i ≥ N, P N i
    · exact ⟨N, le_rfl, fun _ => hn⟩
    obtain ⟨j, hj, hj'⟩ := not_forall₂.mp hn
    exact ⟨j, hj, fun hjp => (hj' hjp).elim⟩
  choose k hk hp using hex
  filter_upwards [h k (Eventually.of_forall hk)] with N hN
  exact hp N hN

/-- Uniform absolute error for all indices j ≥ N, with arbitrary precision. -/
theorem brRead_diagonal_uniform (p : Poly) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ j ≥ N, ‖brRead (brCentered j * p) N -
      (Real.log 2 : ℂ) * evalP p * (5 / 4 : ℂ) ^ N‖ < ε := by
  apply eventually_all_tail
  intro k hk
  have ht := (brRead_diagonal_error p k hk).norm
  rw [norm_zero] at ht
  exact ht.eventually (gt_mem_nhds hε)

/-- The same fixed threshold separates all relations, including singular
ones, from every nonrelation once the stage is sufficiently large for p. -/
theorem brRead_diagonal_test (p : Poly) :
    ∀ᶠ N in atTop, ∀ j ≥ N, (1 < ‖brRead (brCentered j * p) N‖ ↔ ¬ Relation p) := by
  apply eventually_all_tail
  intro k hk
  by_cases hp : Relation p
  · have ht := (brRead_diagonal_zero p hp k hk).norm
    rw [norm_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with N hN
    exact iff_of_false (not_lt_of_ge (le_of_lt hN)) (fun hn => hn hp)
  · filter_upwards [(brRead_diagonal_atTop p hp k hk).eventually_gt_atTop 1] with N hN
    exact iff_of_true hN hp

/-- One successful index per cofinal stage suffices. -/
theorem algebraicIndependent_iff_brRead_diagonal :
    AlgebraicIndependent ℚ zetaJet ↔
      ∀ p : Poly, p ≠ 0 → ∃ᶠ N in atTop, ∃ j ≥ N, 1 < ‖brRead (brCentered j * p) N‖ := by
  constructor
  · intro ha p hp
    apply Eventually.frequently
    filter_upwards [brRead_diagonal_test p] with N hN
    exact ⟨N, le_rfl, (hN N le_rfl).mpr (fun hr => hp (relation_zero_of_independent ha hr))⟩
  · intro h
    apply algebraicIndependent_iff.mpr
    intro p he
    by_contra hp
    apply h p hp
    filter_upwards [brRead_diagonal_test p] with N hN
    rintro ⟨j, hj, hread⟩
    exact (hN j hj).mp hread ((relation_iff_eval_eq_zero p).mpr he)

/-- A single prescribed schedule works for all polynomials, with thresholds
depending on the polynomial. In particular one may take k(N) = N. -/
theorem algebraicIndependent_iff_brRead_schedule (k : ℕ → ℕ)
    (hk : ∀ᶠ N in atTop, N ≤ k N) :
    AlgebraicIndependent ℚ zetaJet ↔
      ∀ p : Poly, p ≠ 0 → ∃ᶠ N in atTop, 1 < ‖brRead (brCentered (k N) * p) N‖ := by
  constructor
  · intro ha p hp
    apply Eventually.frequently
    filter_upwards [brRead_diagonal_test p, hk] with N hN hle
    exact (hN _ hle).mpr fun hr => hp (relation_zero_of_independent ha hr)
  · intro h
    apply algebraicIndependent_iff_brRead_diagonal.mpr
    intro p hp
    exact ((h p hp).and_eventually hk).mono fun N hN => ⟨k N, hN.2, hN.1⟩

/-- Under the rank input one may also arrange escape from a prescribed
finite-dimensional rational space at each N. The sequence is chosen
before p. Along this sequence each exact multiplier preserves relations. -/
theorem CX_BR.centered_recovery (h : CX_BR) (W : ℕ → Submodule ℚ ℂ)
    (hW : ∀ N, FiniteDimensional ℚ (W N)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      (∀ N, Irrational (zetaJet (k N, 0)).re ∧ evalP (brCentered (k N)) ∉ W N) ∧
      Tendsto (fun N => evalP (brCentered (k N))) atTop (𝓝 0) ∧
      ∀ p : Poly, (∀ N, Relation (brCentered (k N) * p) ↔ Relation p) ∧
        Tendsto (fun N => brRead (brCentered (k N) * p) N -
          (Real.log 2 : ℂ) * evalP p * (5 / 4 : ℂ) ^ N) atTop (𝓝 0) := by
  obtain ⟨k, hk, hseq, ht⟩ := h.centered_sequence W hW
  refine ⟨k, hk, hseq, ht, fun p => ⟨?_, brRead_diagonal_error p k
    (Eventually.of_forall fun N => hk.id_le N)⟩⟩
  intro N
  apply relation_mul_iff_of_eval_ne
  intro he
  exact (hseq N).2 (he.symm ▸ (W N).zero_mem)

end Secondgen.Admission
