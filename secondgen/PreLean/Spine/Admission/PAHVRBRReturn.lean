import PreLean.Spine.Admission.PAHVRBRTraceSchedule

/-!
# Rational dependence of decaying AHVRPNT traces

A single schedule selected using CX_BR suffices for every rational
polynomial. On this schedule an obstruction to algebraic independence
would give a null sequence with a linearly independent tail.
-/

namespace Secondgen.Admission

open Filter
open scoped Topology

variable {k : ℕ → ℕ}

/-- Only null traces are tested, and a return can use any earlier observations. -/
def BRTraceReturn (k : ℕ → ℕ) : Prop :=
  ∀ p : Poly, Tendsto (brTrace k p) atTop (𝓝 0) →
    ∃ᶠ N in atTop, brTrace k p N ∈ brPast (brTrace k p) N

theorem BRTraceSchedule.algebraicIndependent_iff_return (s : BRTraceSchedule k) :
    AlgebraicIndependent ℚ zetaJet ↔ BRTraceReturn k := by
  have hk : ∀ᶠ N in atTop, N ≤ k N := Eventually.of_forall fun N => s.strictMono.id_le N
  constructor
  · intro ha p ht
    have hp := (brTrace_zero_iff p k hk).mp ht
    apply Eventually.frequently
    filter_upwards with N
    have hz : brTrace k p N = 0 := by
      rw [brTrace_of_relation hp, relation_zero_of_independent ha hp, brExact_zero, mul_zero]
    rw [hz]
    exact Submodule.zero_mem _
  · intro h
    by_contra hd
    obtain ⟨p, hp, _, _, ⟨i, hi⟩, hg⟩ := exists_minimal_transverse_relation hd
    exact h p ((brTrace_zero_iff p k hk).mpr hp) (s.eventually_outside hp ⟨i, hi, hg i hi⟩)

/-- The finite reading can replace the null-sequence premise. At a cofinal
set of stages either the fixed threshold is exceeded or the exact trace
lies in the rational span of the earlier exact responses. -/
theorem BRTraceSchedule.algebraicIndependent_iff_finite_or_return (s : BRTraceSchedule k) :
    AlgebraicIndependent ℚ zetaJet ↔
      ∀ p : Poly, ∃ᶠ N in atTop, 1 < ‖brRead (brCentered (k N) * p) N‖ ∨
        brTrace k p N ∈ brPast (brTrace k p) N := by
  have hk : ∀ᶠ N in atTop, N ≤ k N := Eventually.of_forall fun N => s.strictMono.id_le N
  rw [s.algebraicIndependent_iff_return]
  constructor
  · intro h p
    by_cases hp : Relation p
    · exact (h p ((brTrace_zero_iff p k hk).mpr hp)).mono fun _ hm => Or.inr hm
    · apply Eventually.frequently
      filter_upwards [brRead_diagonal_test p] with N hN
      exact Or.inl ((hN _ (s.strictMono.id_le N)).mpr hp)
  · intro h p ht
    have hp := (brTrace_zero_iff p k hk).mp ht
    refine ((h p).and_eventually (brRead_diagonal_test p)).mono ?_
    intro N hN
    exact hN.1.resolve_left fun he => (hN.2 _ (s.strictMono.id_le N)).mp he hp

/-- Even a prescribed shrinking tolerance suffices. The resulting schedule
is chosen before the polynomial and forces each relation below that bound. -/
theorem CX_BR.shrinking_trace_criterion (h : CX_BR)
    (δ : ℕ → ℝ) (hδ : ∀ N, 0 < δ N) (ht : Tendsto δ atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, BRTraceSchedule k ∧
      (∀ p : Poly, Relation p → ∀ᶠ N in atTop, ‖brTrace k p N‖ < δ N) ∧
      (AlgebraicIndependent ℚ zetaJet ↔
        ∀ p : Poly, (∀ᶠ N in atTop, ‖brTrace k p N‖ < δ N) →
          ∃ᶠ N in atTop, brTrace k p N ∈ brPast (brTrace k p) N) := by
  obtain ⟨k, s, _, hsmall⟩ := h.exists_trace_schedule (fun _ => ⊥) (fun _ => by infer_instance)
    δ hδ
  refine ⟨k, s, hsmall, ?_⟩
  rw [s.algebraicIndependent_iff_return]
  constructor
  · intro hr p hp
    exact hr p (squeeze_zero_norm' (hp.mono fun _ hN => hN.le) ht)
  · intro hr p hp
    exact hr p (hsmall p ((brTrace_zero_iff p k
      (Eventually.of_forall fun N => s.strictMono.id_le N)).mp hp))

end Secondgen.Admission
