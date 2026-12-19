import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHBoundedTail
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHObstruction

/-!
# Apply the half rows to the common arithmetic and analytic tests

The input sequence is identified by its own linear rows and a bound on
its direct differences. No agreement with any actual zeta value is assumed.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Anchored OZDIAsym.OddDensity

theorem retained_of_bounded {y : ℕ → ℝ} (hy : BoundedTail y) (B n : ℕ) :
    Retained B n y := fun _ hj _ => determined_positive hy (by omega)

theorem no_rational_tail {k : ℕ} (hk : 0 < k) :
    OutsideQ (Z k) ↔ ¬ ∃ (y : ℕ → ℝ) (q : ℚ),
      BoundedTail y ∧ 1 + y k = (q : ℝ) := by
  have he : ((1 + centered k : ℝ) : ℂ) = Z k := by
    rw [Complex.ofReal_add, Complex.ofReal_one, centered_Z]
    ring
  constructor
  · rintro hout ⟨y,q,hy,hq⟩
    rw [determined_positive hy hk] at hq
    apply hout q
    rw [← he, hq, Complex.ofReal_ratCast]
  · intro hn q hq
    apply hn
    refine ⟨centered,q,centered_bounded_tail,Complex.ofReal_injective ?_⟩
    rw [he, hq, Complex.ofReal_ratCast]

theorem rank_of_half_rows {y : ℕ → ℝ} (hy : BoundedTail y)
    {k B n : ℕ} (hn : B < n) (hk : k ≤ B) (ht : tailRank B n y k) :
    OutsideQ (Z k) := tailRank_sound hn (retained_of_bounded hy B n) hk ht

theorem rh_of_half_rows (σ : ℕ → ℕ) (Y : ℕ → ℕ → ℝ)
    (hn : ∀ M, M^2 < σ M) (hy : ∀ M, BoundedTail (Y M))
    (h : FrequentTest (fun M => tailSampleTest (σ M) (Y M) M)) :
    RiemannHypothesis :=
  rh_of_tail_tests σ Y hn (fun M => retained_of_bounded (hy M) _ _) h

theorem common_half_rows (hBR : CX_BR) :
    ∃ σ : ℕ → ℕ, BRTraceSchedule σ ∧ ∀ M : ℕ, M^2 < σ M ∧
      ∀ Y : ℕ → ℝ, BoundedTail Y →
        (∀ k ≤ M^2, OutsideQ (Z k) ↔ tailRank (M^2) (σ M) Y k) ∧
        (∀ w, tailSampleTest (σ M) Y M w ↔
          SampleTest (delta (samples riemannZeta)) M w) := by
  obtain ⟨σ,hs,hh⟩ := common_tail_bridge hBR
  exact ⟨σ,hs,fun M => ⟨(hh M).1, fun Y hy =>
    (hh M).2 Y (retained_of_bounded hy _ _)⟩⟩

#print axioms no_rational_tail
#print axioms rank_of_half_rows
#print axioms rh_of_half_rows
#print axioms common_half_rows

end Secondgen.Admission.OddURH

end
