import EmporerAllDimensions.Spine.DomainPrefix
import EmporerAllDimensions.Spine.RapidAbsorption
import EmporerAllDimensions.Spine.SchwartzSeries

/-!
Scalar coordinates by two independent retractions. The first is explicit
sampling. The reverse one follows from a pointwise expansion with controlled
coefficients and atoms. The slice and scalar arguments are kept independent.
-/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.ScalarBridge

open AttackOnStokes.Bridges.DomainFrechetIsomorphism
open DomainReduction SchwartzSplit SchwartzSampling SchwartzSeries RapidAbsorption

attribute [local instance] rapidTopology RapidRows.rapidGroup

variable {d : ℕ}

/-- Only a left inverse on Schwartz inputs is needed. -/
def Retract (d : ℕ) : Prop :=
  ∃ j : Scalar d →L[ℝ] rapidSpace, ∃ r : rapidSpace →L[ℝ] Scalar d,
    ∀ f, r (j f) = f

theorem scalar_iff_retract (d : ℕ) [NeZero d] : ScalarRapid d ↔ Retract d := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.toContinuousLinearMap, e.symm.toContinuousLinearMap, e.symm_apply_apply⟩
  · rintro ⟨j,r,h⟩
    exact ⟨of_retractions j r h (sample d) (sectionMap d) (sample_section d)⟩

theorem of_expansion [NeZero d] (e : Expansion d) : ScalarRapid d :=
  (scalar_iff_retract d).mpr
    ⟨analyze e.coeff e.rapid, synth e.atoms e.polynomial, left_inverse e⟩

theorem lower [NeZero d] (s : Slice d) (h : ScalarRapid (d+1)) : ScalarRapid d := by
  obtain ⟨e⟩ := h
  apply (scalar_iff_retract d).mpr
  refine ⟨e.toContinuousLinearMap.comp s.ext, s.avg.comp e.symm.toContinuousLinearMap, ?_⟩
  intro f
  change s.avg (e.symm (e (s.ext f))) = f
  rw [e.symm_apply_apply, s.avg_ext]

/-- Every scalar Schwartz function occurs as one coordinate of the
solenoidal splitting in its own dimension. -/
theorem scalar_of_solenoidal [NeZero d] (s : Slice d)
    (h : EuclideanSequenceBridge (d+1)) : ScalarRapid (d+1) := by
  obtain ⟨e⟩ := h
  let T := s.equiv.symm.trans e
  let put : Scalar (d+1) →L[ℝ] (Fields d × (Fin d → Scalar (d+1))) :=
    (0 : Scalar (d+1) →L[ℝ] Fields d).prod
      (ContinuousLinearMap.pi (fun _ : Fin d => ContinuousLinearMap.id ℝ (Scalar (d+1))))
  let get : (Fields d × (Fin d → Scalar (d+1))) →L[ℝ] Scalar (d+1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Scalar (d+1)) 0).comp
      (ContinuousLinearMap.snd ℝ _ _)
  apply (scalar_iff_retract (d+1)).mpr
  refine ⟨T.toContinuousLinearMap.comp put, get.comp T.symm.toContinuousLinearMap, ?_⟩
  intro f
  change get (T.symm (T (put f))) = f
  rw [T.symm_apply_apply]
  rfl

theorem solenoidal_of_same_dimension (s : ∀ n : ℕ, 1 ≤ n → Slice n)
    (d : ℕ) (hd : 2 ≤ d) (h : ScalarRapid d) : EuclideanSequenceBridge d := by
  induction d, hd using Nat.le_induction with
  | base => exact euclidean_two (s 1 le_rfl) h
  | succ n hn ih =>
    letI : NeZero n := ⟨by omega⟩
    exact euclidean_step hn (s n (by omega)) h (ih (lower (s n (by omega)) h))

theorem domain_iff_scalar (s : ∀ n : ℕ, 1 ≤ n → Slice n) (d : ℕ) (hd : 2 ≤ d) :
    DomainFrechetIso d ↔ ScalarRapid d := by
  rw [domain_iff_euclidean d hd]
  refine ⟨?_, solenoidal_of_same_dimension s d hd⟩
  cases d with
  | zero => omega
  | succ n =>
    letI : NeZero n := ⟨by omega⟩
    exact scalar_of_solenoidal (s n (by omega))

end EmporerAllDimensions.ScalarBridge
end
