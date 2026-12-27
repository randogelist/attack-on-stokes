import MMSMGaussianFinal.Spine.Qualitative

/-!
# BX44. Mixture failure, independent resampling and finite rotations

The three-copy law handles the mixture. A two-copy marginal law suffices
at interior angles. The two endpoints are projections. The corner laws,
integrability and equality of the step means are consequences.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Set GGHGaussianEmporer MMSMGaussianFinal
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped Classical
set_option autoImplicit false

namespace MMSMQuantumExclusion

section Copies

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- Choose one first coordinate and retain both second coordinates. -/
private def chooseHead (i : Bool) (z : (A × B) × (A × B)) : A × B × B :=
  ((if i then z.2.1 else z.1.1), z.1.2, z.2.2)

private theorem chooseHead_preserving (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (i : Bool) :
    MeasurePreserving (chooseHead i) ((μ.prod ν).prod (μ.prod ν))
      (μ.prod (ν.prod ν)) := by
  have hm : Measurable (chooseHead (A := A) (B := B) i) := by
    unfold chooseHead
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
    · cases i
      · exact measurable_fst.comp measurable_fst
      · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_fst
    · exact measurable_snd.comp measurable_snd
  refine ⟨hm, ?_⟩
  symm
  apply Measure.ext_prod₃
  intro s t r hs ht hr
  rw [Measure.map_apply hm (hs.prod (ht.prod hr))]
  cases i
  · have pre : chooseHead false ⁻¹' (s ×ˢ t ×ˢ r) =
        (s ×ˢ t) ×ˢ ((univ : Set A) ×ˢ r) := by
      ext z
      simp [chooseHead, and_assoc]
    rw [pre]
    simp only [Measure.prod_prod, measure_univ, one_mul] <;> ac_rfl
  · have pre : chooseHead true ⁻¹' (s ×ˢ t ×ˢ r) =
        ((univ : Set A) ×ˢ t) ×ˢ (s ×ˢ r) := by
      ext z
      simp [chooseHead, and_assoc, and_left_comm, and_comm]
    rw [pre]
    simp only [Measure.prod_prod, measure_univ, one_mul] <;> ac_rfl

end Copies

variable {E : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
  {μ : Measure E} [IsProbabilityMeasure μ] {S : Set E}

/-- A null exceptional cylinder stays null under the three-row mixture. -/
theorem mixture_failure_bx44 (hD : μ Sᶜ = 0) (hmix : MixLaw μ) :
    threeLaw μ (failure S) = 0 := by
  have hc : threeLaw μ (Sᶜ ×ˢ (univ : Set (E × E))) = 0 := by
    simp only [threeLaw, Measure.prod_prod, hD, zero_mul]
  refine measure_mono_null ?_ (hmix.preimage_null hc)
  intro z hz
  exact ⟨hz.2.2.2, trivial⟩

/-- Only interior two-draw marginals require a rotation hypothesis. -/
def PairRotationLaw (μ : Measure E) : Prop :=
  ∀ k j : ℕ, 0 < j → j < k →
    QuasiMeasurePreserving (fun p : E × E => rotate k j p.1 p.2) (μ.prod μ) μ

private def rotatedTriple (k j : ℕ) (a b : Bool) (z : Six E) : Triple E :=
  ((if a then z.2.1 else z.1.1), (if b then z.2.2.1 else z.1.2.1),
    rotate k j z.1.2.2 z.2.2.2)

private theorem rotatedTriple_law {k j : ℕ}
    (hpair : QuasiMeasurePreserving (fun p : E × E => rotate k j p.1 p.2)
      (μ.prod μ) μ) (a b : Bool) :
    QuasiMeasurePreserving (rotatedTriple k j a b) (sixLaw μ) (threeLaw μ) := by
  have hx := (chooseHead_preserving μ (μ.prod μ) a).quasiMeasurePreserving
  have hy := (chooseHead_preserving μ μ b).quasiMeasurePreserving
  have hi := QuasiMeasurePreserving.id μ
  have hz := QuasiMeasurePreserving.prodMap hi hpair
  have hyz := QuasiMeasurePreserving.prodMap hi (hz.comp hy)
  exact hyz.comp hx

private theorem corners_zero_of_pair {k j : ℕ} (hf : threeLaw μ (failure S) = 0)
    (hpair : QuasiMeasurePreserving (fun p : E × E => rotate k j p.1 p.2)
      (μ.prod μ) μ) :
    ∀ᵐ z ∂sixLaw μ, ∀ a b : Bool, corner S k j z a b = 0 := by
  refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
  have hz : ∀ᵐ z ∂sixLaw μ, rotatedTriple k j a b z ∉ failure S :=
    measure_eq_zero_iff_ae_notMem.mp ((rotatedTriple_law hpair a b).preimage_null hf)
  refine hz.mono fun z h => ?_
  unfold corner
  exact if_neg h

/-- All eight independent choices vanish on one conull set. -/
theorem resampling_bx44 (hD : μ Sᶜ = 0) (hmix : MixLaw μ) :
    (∀ᵐ z ∂sixLaw μ, ∀ c a b : Bool, corner S 1 (if c then 1 else 0) z a b = 0) ∧
      response μ S 1 = 0 := by
  have hf := mixture_failure_bx44 hD hmix
  refine ⟨ae_all_iff.mpr fun c => ?_, response_zero_of_failure_null μ S hf⟩
  cases c
  · exact corners_zero_of_pair (k := 1) (j := 0) hf Measure.quasiMeasurePreserving_fst
  · exact corners_zero_of_pair (k := 1) (j := 1) hf Measure.quasiMeasurePreserving_snd

/-- The exceptional set can be chosen simultaneously for all the integer
subdivisions and all steps of each rotation. -/
theorem rotated_corners_bx44 (hD : μ Sᶜ = 0) (hmix : MixLaw μ)
    (hrot : PairRotationLaw μ) :
    ∀ᵐ z ∂sixLaw μ, ∀ k j : ℕ, j ≤ k → ∀ a b : Bool, corner S k j z a b = 0 := by
  have hf := mixture_failure_bx44 hD hmix
  refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun j => ?_
  by_cases hj : j ≤ k
  · have hp : QuasiMeasurePreserving (fun p : E × E => rotate k j p.1 p.2)
        (μ.prod μ) μ := by
      by_cases h0 : j = 0
      · subst j
        exact Measure.quasiMeasurePreserving_fst
      rcases hj.eq_or_lt with he | hl
      · subst j
        simp only [rotate, if_neg h0, if_pos rfl]
        exact Measure.quasiMeasurePreserving_snd
      · exact hrot k j (Nat.pos_of_ne_zero h0) hl
    exact (corners_zero_of_pair hf hp).mono fun _ hz _ => hz
  · exact Filter.Eventually.of_forall fun _ h => (hj h).elim

theorem step_zero_bx44 (hD : μ Sᶜ = 0) (hmix : MixLaw μ)
    (hrot : PairRotationLaw μ) (k j : ℕ) (hj : j < k) :
    stepCost S k j =ᵐ[sixLaw μ] 0 := by
  refine (rotated_corners_bx44 hD hmix hrot).mono fun z hz => ?_
  have h₀ := hz k j hj.le
  have h₁ := hz k (j+1) hj
  change ((path S k (j+1) z : ℝ) - (path S k j z : ℝ)) ^ 2 = 0
  simp [path, Rotation.rect, h₀, h₁]

/-- No stationarity or integrability assumption on step costs is needed. -/
theorem rotations_bx44 (hD : μ Sᶜ = 0) (hmix : MixLaw μ)
    (hrot : PairRotationLaw μ) :
    (∀ k : ℕ, 0 < k → response μ S k = 0) ∧ Steps μ S ∧
      SmallRotation (response μ S) := by
  have hs := step_zero_bx44 hD hmix hrot
  have hint (k j : ℕ) (hj : j < k) :
      (∫ z, stepCost S k j z ∂sixLaw μ) = 0 := by
    exact (integral_congr_ae (hs k j hj)).trans (integral_zero' (Six E) ℝ)
  have hr (k : ℕ) (hk : 0 < k) : response μ S k = 0 := hint k 0 hk
  refine ⟨hr, ⟨?_, ?_⟩, ?_⟩
  · intro k _ j hj
    exact (integrable_zero (Six E) ℝ (sixLaw μ)).congr (hs k j hj).symm
  · intro k hk j hj
    exact (hint k j hj).trans (hr k hk).symm
  · intro ε hε K
    refine ⟨K+1, Nat.le_succ _, Nat.succ_pos _, ?_⟩
    rw [hr (K+1) (Nat.succ_pos _), mul_zero]
    exact hε

/-- The registered finite-action windows inherit the small-angle test. -/
theorem rotationTest_of_zeroDefect {A : ActionProfile E} (hz : ZeroDefect μ A)
    (hmix : MixLaw μ) (hrot : PairRotationLaw μ) :
    RotationTest μ A := by
  intro n
  exact (rotations_bx44 ((zero_iff_levels_null μ A).mp hz n) hmix hrot).2.2

end MMSMQuantumExclusion
end
