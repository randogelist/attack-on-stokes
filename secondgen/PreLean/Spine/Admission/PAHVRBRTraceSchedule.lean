import PreLean.Spine.Admission.PAHVRBRHistory
import PreLean.Spine.Admission.PAHVRBRSelection
import PreLean.Spine.Admission.PAHVRBRExact
import PreLean.Spine.Admission.PAHVREnvelope

/-!
# One sequence of rationally independent centered values for all polynomials

At stage N include the first N polynomials and the constant coefficient
row 1. Each row contributes only finitely many forbidden ratios. This
allows one choice to enforce independence for all active rows at once.
-/

namespace Secondgen.Admission

open Filter
open scoped Topology

/-- A new nonzero observation on a relation must eventually add a rational
direction, even after including the whole initial segment of the sequence. -/
structure BRTraceSchedule (k : ℕ → ℕ) : Prop where
  strictMono : StrictMono k
  independent : LinearIndependent ℚ (fun N => evalP (brCentered (k N)))
  escape : ∀ p : Poly, Relation p → ∀ᶠ N in atTop,
    brExact p N ≠ 0 → brTrace k p N ∉ brPast (brTrace k p) N

theorem brExact_zero (N : ℕ) : brExact 0 N = 0 := by
  simp [brExact, ahvrBinomial, ahvrResponseSeq_eq, PFunctional]

/-- At each stage the new multiplier may also have to avoid a specified
finite-dimensional space and satisfy an arbitrarily small positive bound. -/
theorem CX_BR.exists_trace_schedule (h : CX_BR)
    (W : ℕ → Submodule ℚ ℂ) (hW : ∀ N, FiniteDimensional ℚ (W N))
    (δ : ℕ → ℝ) (hδ : ∀ N, 0 < δ N) :
    ∃ k : ℕ → ℕ, BRTraceSchedule k ∧
      (∀ N, Irrational (zetaJet (k N, 0)).re ∧ evalP (brCentered (k N)) ∉ W N) ∧
      ∀ p : Poly, Relation p → ∀ᶠ N in atTop, ‖brTrace k p N‖ < δ N := by
  obtain ⟨P, hP⟩ := exists_ahvr_enumeration
  let c : ℕ → ℕ → ℂ := fun j N =>
    if j = 0 then 1 else brExact (P (j - 1)).val N
  let V (N : ℕ) (u : ℕ → ℕ) := W N ⊔ brHistorySpace c N u
  have hV (N : ℕ) (u : ℕ → ℕ) : FiniteDimensional ℚ (V N u) := by
    let _ := hW N
    let _ := brHistorySpace_finite c N u
    unfold V
    infer_instance
  have hloc (N : ℕ) (u v : ℕ → ℕ) (hu : ∀ i < N, u i = v i) : V N u = V N v := by
    unfold V
    rw [brHistorySpace_congr c N u v hu]
  obtain ⟨k, hk, hs⟩ := h.centered_selection V hV hloc
    (fun N => δ N / 2 ^ N) (fun N => div_pos (hδ N) (by positivity))
  have hout (N : ℕ) : evalP (brCentered (k N)) ∉ brHistorySpace c N k :=
    fun hm => (hs N).2.1 (Submodule.mem_sup_right hm)
  refine ⟨k, ⟨hk, ?_, ?_⟩, ?_, ?_⟩
  · apply brPast_linearIndependent
    intro N
    simpa only [c, if_true, mul_one] using
      brHistorySpace_escape c N k (hout N) 0 (Nat.zero_le N) (by simp [c])
  · intro p hp
    by_cases hz : p = 0
    · subst p
      exact Eventually.of_forall fun N hn => (hn (brExact_zero N)).elim
    obtain ⟨j, hj⟩ := hP ⟨p, hz⟩
    have hc (i : ℕ) : c (j + 1) i = brExact p i := by simp [c, hj]
    filter_upwards [eventually_ge_atTop (j + 1)] with N hN
    intro hn
    have ht := brHistorySpace_escape c N k (hout N) (j + 1) hN (by rw [hc]; exact hn)
    simpa only [hc, show brTrace k p =
      (fun i => evalP (brCentered (k i)) * brExact p i) from funext (brTrace_of_relation hp k)]
      using ht
  · intro N
    exact ⟨(hs N).1, fun hm => (hs N).2.1 (Submodule.mem_sup_left hm)⟩
  · intro p hp
    have ht := (ahvrBinomial_div_two_pow p.vars p).norm
    simp only [norm_zero, norm_div, norm_pow, Complex.norm_two] at ht
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with N hN
    have hpos : (0 : ℝ) < 2 ^ N := by positivity
    have hb : ‖brExact p N‖ < (2 : ℝ) ^ N := by
      simpa only [one_mul, brExact] using (div_lt_iff₀ hpos).mp hN
    rw [brTrace_of_relation hp, norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb.le (norm_nonneg _))
      ((lt_div_iff₀ hpos).mp (hs N).2.2)

variable {k : ℕ → ℕ}

theorem BRTraceSchedule.preserves (s : BRTraceSchedule k) (p : Poly) (N : ℕ) :
    Relation (brCentered (k N) * p) ↔ Relation p :=
  relation_mul_iff_of_eval_ne _ _ (s.independent.ne_zero N)

theorem BRTraceSchedule.eventually_outside (s : BRTraceSchedule k) {p : Poly}
    (hp : Relation p) (hg : ∃ i ∈ p.vars, gradient p i ≠ 0) :
    ∀ᶠ N in atTop, brTrace k p N ∉ brPast (brTrace k p) N := by
  filter_upwards [s.escape p hp, (ahvrBinomial_norm_atTop p.vars p hg).eventually_gt_atTop 0]
    with N he hN
  exact he (norm_pos_iff.mp hN)

theorem BRTraceSchedule.independent_tail (s : BRTraceSchedule k) {p : Poly}
    (hp : Relation p) (hg : ∃ i ∈ p.vars, gradient p i ≠ 0) :
    ∃ L : ℕ, LinearIndependent ℚ (fun n : ℕ => brTrace k p (L + n)) :=
  brPast_tail_linearIndependent (s.eventually_outside hp hg)

end Secondgen.Admission
