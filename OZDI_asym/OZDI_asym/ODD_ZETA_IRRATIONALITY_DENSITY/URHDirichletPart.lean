import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHBridge
import Mathlib.NumberTheory.LSeries.Convolution

/-! Dirichlet series for finite products and inverses of character L-functions
in the half-plane of absolute convergence. -/

noncomputable section

namespace Secondgen.Admission.OddURH

open scoped LSeries.notation

inductive DirichletPart : (ℂ → ℂ) → Prop where
  | unit : DirichletPart (fun _ => 1)
  | atom {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : DirichletPart χ.LFunction
  | mul {A B : ℂ → ℂ} : DirichletPart A → DirichletPart B →
      DirichletPart (fun s => A s * B s)
  | inv {A : ℂ → ℂ} : DirichletPart A → DirichletPart (fun s => (A s)⁻¹)

/-- The unit series is supported at the integer 1. -/
theorem one_inverse_series : HasInverseSeries (fun _ => 1) := by
  refine ⟨LSeries.delta, ?_⟩
  intro s _
  change HasSum (LSeries.term LSeries.delta s) (1 : ℂ)⁻¹
  rw [inv_one]
  exact (hasSum_ite_eq (1 : ℕ) (1 : ℂ)).congr_fun (LSeries.term_delta s)

/-- The reciprocal of the product has the convolution of the two sequences
of reciprocal coefficients. -/
theorem HasInverseSeries.mul {A B : ℂ → ℂ} (ha : HasInverseSeries A)
    (hb : HasInverseSeries B) : HasInverseSeries (fun s => A s * B s) := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  refine ⟨LSeries.convolution a b, ?_⟩
  intro s hs
  change LSeriesHasSum (LSeries.convolution a b) s (A s * B s)⁻¹
  rw [mul_inv]
  exact (ha s hs).convolution (hb s hs)

private theorem direct_character_series {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    HasInverseSeries (fun s => (χ.LFunction s)⁻¹) := by
  refine ⟨↗χ, ?_⟩
  intro s hs
  change LSeriesHasSum ↗χ s ((χ.LFunction s)⁻¹)⁻¹
  rw [inv_inv, χ.LFunction_eq_LSeries hs]
  exact (χ.LSeriesSummable_of_one_lt_re hs).LSeriesHasSum

/-- Keeping both expansions lets the inverse constructor exchange their roles. -/
theorem DirichletPart.series {A : ℂ → ℂ} (h : DirichletPart A) :
    HasInverseSeries A ∧ HasInverseSeries (fun s => (A s)⁻¹) := by
  induction h with
  | unit =>
    exact ⟨one_inverse_series, by simpa only [inv_one] using one_inverse_series⟩
  | atom χ =>
    exact ⟨dirichlet_reciprocal χ, direct_character_series χ⟩
  | mul _ _ ihA ihB =>
    refine ⟨ihA.1.mul ihB.1, ?_⟩
    simpa only [mul_inv] using ihA.2.mul ihB.2
  | inv _ ih =>
    exact ⟨ih.2, by simpa only [inv_inv] using ih.1⟩

#print axioms one_inverse_series
#print axioms HasInverseSeries.mul
#print axioms DirichletPart.series

end Secondgen.Admission.OddURH

end
