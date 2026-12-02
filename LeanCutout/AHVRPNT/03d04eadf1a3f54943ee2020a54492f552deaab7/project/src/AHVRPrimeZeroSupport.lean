import AHVRPrimeMultiplicity

/-! Compactly supported tests meet only finitely many zeros of a character completion. -/

noncomputable section

open Filter Set
open scoped Topology CompactlySupported

namespace AHVR.PrimeReconstruction

variable {q : ℕ} [NeZero q]

/-- Finiteness holds for any compact set of ordinates, using the analytic
identity principle and a nonzero value of the completion at 1. -/
theorem finite_zeros_on_compact (χ : DirichletCharacter ℂ q) {K : Set ℝ}
    (hK : IsCompact K) :
    {t : ℝ | t ∈ K ∧ Character.completion χ (criticalPoint t) = 0}.Finite := by
  let V : Set ℂ := criticalPoint '' K
  let U : Set ℂ := {z | Character.completion χ z ≠ 0}
  have hV : IsCompact V := hK.image criticalPoint_continuous
  have hU : U ∈ codiscreteWithin (univ : Set ℂ) :=
    ((completion_analyticOn χ).eqOn_zero_or_eventually_ne_zero_of_preconnected
      isPreconnected_univ).resolve_left (completion_not_eqOn_zero χ)
  have hfin : (V \ U).Finite :=
    hV.finite_sdiff_of_mem_codiscreteWithin ((Filter.codiscreteWithin_mono (subset_univ V)) hU)
  apply (hfin.image Complex.im).subset
  rintro t ⟨ht, hz⟩
  refine ⟨criticalPoint t, ⟨mem_image_of_mem _ ht, ?_⟩, criticalPoint_im t⟩
  exact fun hne => hne hz

theorem finite_zeroStatistic_support (χ : DirichletCharacter ℂ q)
    (f : C_c(ℝ, ℝ)) :
    (Function.support (fun t : ℝ => (multiplicity χ t : ℝ) * f t)).Finite := by
  apply (finite_zeros_on_compact χ f.hasCompactSupport).subset
  intro t ht
  change (multiplicity χ t : ℝ) * f t ≠ 0 at ht
  refine ⟨subset_tsupport (f : ℝ → ℝ) (right_ne_zero_of_mul ht), ?_⟩
  apply (multiplicity_pos_iff χ t).mp
  apply Nat.pos_of_ne_zero
  intro hz
  exact ht (by simp [hz])

theorem zeroStatistic_summable (χ : DirichletCharacter ℂ q) (f : C_c(ℝ, ℝ)) :
    Summable (fun t : ℝ => (multiplicity χ t : ℝ) * f t) :=
  summable_of_hasFiniteSupport (finite_zeroStatistic_support χ f)

end AHVR.PrimeReconstruction
