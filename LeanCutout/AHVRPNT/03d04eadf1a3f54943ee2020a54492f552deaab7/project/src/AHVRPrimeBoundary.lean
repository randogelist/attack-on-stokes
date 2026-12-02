import AHVRPrimeReconstruction
import AHVRPrimeContinuation
import AHVRPrimeGrowth

/-! Uniform vertical-height reconstruction from a raw prime-counting bound
for one primitive Dirichlet character. All constants below may depend on the
character and on the compact height set. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology CompactlySupported

namespace AHVR.PrimeReconstruction

/-- The square-root/log-squared PNT for the centered twisted von Mangoldt
count. Writing log q and the small-cutoff constant inside L allows every
fixed conductor, including conductor one. -/
def RawCharacterEstimate {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop :=
  ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t ∈ Ioi (1 : ℝ),
    ‖psiError χ t‖ ≤ C * (L + Real.log t)^2 * t^(1/2 : ℝ)

theorem boundaryPrimeEstimate_of_characterPNT {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (h : RawCharacterEstimate χ) :
    BoundaryPrimeEstimate χ := by
  obtain ⟨L, C, hL, hC, hraw⟩ := h
  intro K hK
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  let M : ℝ := 2 + |B|
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hE : ∀ᶠ X : ℕ in atTop,
      ‖psiError χ X‖ ≤ C * (L + Real.log X)^2 * (X : ℝ)^(1/2 : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with X hX
    exact hraw X (by change (1 : ℝ) < X; exact_mod_cast (show 1 < X by omega))
  have hT : ∀ᶠ X : ℕ in atTop, ∀ t ∈ Ioi (X : ℝ),
      ‖psiError χ t‖ ≤ C * (L + Real.log t)^2 * t^(1/2 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with X hX
    intro t ht
    exact hraw t (lt_of_le_of_lt (by exact_mod_cast hX : (1 : ℝ) ≤ X) ht)
  let A := C * (L+1)^2
  let D := M*C*(L^2+4*L+5)
  refine ⟨A + D, by dsimp [A, D]; positivity, ?_⟩
  filter_upwards [eventually_mellin_endpoint_bound hL hC hE,
      eventually_scaled_mellin_tail_bound hL hC hM hT,
      eventually_ge_atTop (2 : ℕ), width_tendsto_zero.eventually (gt_mem_nhds zero_lt_one)]
    with X hA hD hX hsmall
  change width X < 1 at hsmall
  intro t ht
  let s := responsePoint X t
  have hσ : s.re = 1/2 + width X := rfl
  have hσpos : (1/2 : ℝ) < s.re := by rw [hσ]; linarith [width_pos hX]
  have hs0 : 0 < s.re := lt_trans (by norm_num) hσpos
  have hsM : ‖s‖ ≤ M := by
    apply (Complex.norm_le_abs_re_add_abs_im s).trans
    rw [abs_of_pos hs0, hσ]
    change 1/2 + width X + |t| ≤ 2 + |B|
    have htB : |t| ≤ B := hB t ht
    linarith only [htB, le_abs_self B, hsmall]
  have hId := fullMellin_eq_correctedResponse χ hp L C hC hraw hσpos
  have hint : IntegrableOn (mellinIntegrand χ s) (Ioi (1 : ℝ)) := by
    exact mellinIntegrand_integrable_of_sqrtLogSquared L C hσpos (psiError_measurable χ) hraw
  have hdecomp := correctedPrimeSum_sub_fullMellin χ (show 1 ≤ X by omega) hs0 hint
  have hreal : approxResponse χ X t - exactResponse χ X t =
      -(correctedPrimeSum χ X s - fullMellin χ s).re := by
    change (completionCorrection χ s - correctedPrimeSum χ X s).re -
      (characterResponse χ s).re = _
    rw [hId]
    simp only [Complex.sub_re]
    ring
  rw [hreal, abs_neg]
  calc
    _ ≤ ‖correctedPrimeSum χ X s - fullMellin χ s‖ := Complex.abs_re_le_norm _
    _ ≤ ‖(X : ℂ)^(-s) * psiError χ X‖ +
        ‖s * ∫ u in Ioi (X : ℝ), mellinIntegrand χ s u‖ := by
      rw [hdecomp]
      exact norm_sub_le _ _
    _ ≤ A * primeTailRate 5 X + D * primeTailRate 5 X :=
      add_le_add (hA s hσ) (hD s hσ hsM)
    _ = _ := (add_mul _ _ _).symm

end AHVR.PrimeReconstruction

namespace AHVR

open PrimeReconstruction

/-- The weighted prime-power reconstruction of the completed Dirichlet zero
divisor, assuming only the raw character PNT estimate and the AHVR witness. -/
theorem zeroCountingMeasure_from_primePowers_of_characterPNT
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    {ι : Type} {γ : ι → ℝ} (w : CharacterWitness χ ι γ)
    (h : RawCharacterEstimate χ) (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => primeStatistic χ X f) atTop (𝓝 (zeroStatistic χ f)) :=
  zeroCountingMeasure_from_primePowers_of_boundaryEstimate χ w
    (boundaryPrimeEstimate_of_characterPNT χ hp h) f

end AHVR
