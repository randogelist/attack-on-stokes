import MMSMPhysical.LocalNative.Deterministic.PW.Spine.TimeRate

/-! The same spatial product induction applies to uniform bounds.
No continuity or differentiability assumption is needed on the time set. -/
noncomputable section
open BTierLeanTreeMirror MeasureTheory Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic.PW
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {M : Chart d Ω}

namespace RateProof

def boundedClass (M : Chart d Ω) (I : Set ℝ) : Regularity M I where
  valid u := ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ I, ‖u t‖ ≤ C
  congr := by
    rintro u v ⟨C, hC, h⟩ he
    exact ⟨C, hC, fun t ht => by rw [he t ht]; exact h t ht⟩
  add := by
    rintro u v ⟨C, hC, h⟩ ⟨D, hD, k⟩
    exact ⟨C+D, add_nonneg hC hD, fun t ht =>
      (norm_add_le _ _).trans (add_le_add (h t ht) (k t ht))⟩
  sub := by
    rintro u v ⟨C, hC, h⟩ ⟨D, hD, k⟩
    exact ⟨C+D, add_nonneg hC hD, fun t ht =>
      (norm_sub_le _ _).trans (add_le_add (h t ht) (k t ht))⟩
  scale := by
    rintro c u ⟨C, hC, h⟩
    refine ⟨‖c‖*C, mul_nonneg (norm_nonneg _) hC, fun t ht => ?_⟩
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (h t ht) (norm_nonneg _)
  linear := by
    rintro A u ⟨C, hC, h⟩
    exact ⟨‖A‖*C, mul_nonneg (norm_nonneg _) hC, fun t ht =>
      (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h t ht) (norm_nonneg _))⟩
  bilinear := by
    rintro A u v ⟨C, hC, h⟩ ⟨D, hD, k⟩
    refine ⟨‖A‖*C*D, by positivity, fun t ht => ?_⟩
    exact (A.le_opNorm₂ _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (h t ht) (norm_nonneg _)) (k t ht)
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) hC))

end RateProof

open RateProof

theorem rateBound (P : ProductFacts M) (ν : MMSM.RealViscosity)
    (hd : 2 ≤ d) (hw : Translation.AdditiveWave M) {I : Set ℝ} {z w : ℝ → M.X}
    (hz : ∀ t ∈ I, z t ∈ M.smoothCore)
    (hb : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ I, ‖M.higher m (z t)‖ ≤ C)
    (he : ∀ t ∈ I, twice M (w t) = timeRHS P ν (z t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ I, ‖w t‖ ≤ C := by
  let J := boundedClass M I
  have hj : Jets M I J z := fun m =>
    ⟨fun t => M.higher m (z t), hb m, fun t ht => higher_spec M (hz t ht) m⟩
  have hf := hj.rhs P ν hd hw
  change J.valid w
  apply J.congr (hf.order 2)
  intro t ht
  exact twice_injective M ((he t ht).trans (twice_higher (hf.core ht)).symm)

end MMSMPhysical.LocalNative.Deterministic.PW
end
