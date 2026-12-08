import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.WX_PRIME_LOCAL_SPECTRAL_LIMIT_uncompiled

/-!
WX04 finite spectral normalization bridge.

This file formalizes the finite-dimensional trace normalization and its exact
first/second moment identities. The prime-uniform effective-rank estimate is
NOT assumed to hold here; it remains the source-side WX04-E1 obligation.

Prepared source only. This file is deliberately named _uncompiled.
-/

noncomputable section
open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation1.WX04Normalization

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- First spectral moment (the trace of a positive diagonal readout). -/
def spectralTrace (λ : ι → ℝ) : ℝ :=
  ∑ i, λ i

/-- Second spectral moment (the squared Frobenius norm for a symmetric readout). -/
def spectralSecondMoment (λ : ι → ℝ) : ℝ :=
  ∑ i, (λ i)^2

/-- Effective rank of a finite positive spectral list. -/
def effectiveRank (λ : ι → ℝ) : ℝ :=
  (spectralTrace λ)^2 / spectralSecondMoment λ

/-- Canonical scale making the empirical first moment equal to one. -/
def traceScale (λ : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ) / spectralTrace λ

/-- Eigenvalues after trace normalization. -/
def normalizedEigenvalue (λ : ι → ℝ) (i : ι) : ℝ :=
  traceScale λ * λ i

/-- Positivity of the finite trace. -/
theorem spectralTrace_pos (λ : ι → ℝ) (hλ : ∀ i, 0 < λ i) :
    0 < spectralTrace λ := by
  unfold spectralTrace
  exact Finset.sum_pos (fun i hi => hλ i) Finset.univ_nonempty

/-- Positivity of the finite second spectral moment. -/
theorem spectralSecondMoment_pos (λ : ι → ℝ) (hλ : ∀ i, 0 < λ i) :
    0 < spectralSecondMoment λ := by
  unfold spectralSecondMoment
  apply Finset.sum_pos
  · intro i hi
    exact sq_pos_of_pos (hλ i)
  · exact Finset.univ_nonempty

/-- The cardinality of a nonempty finite index type is positive. -/
theorem card_real_pos (ι : Type*) [Fintype ι] [Nonempty ι] :
    0 < (Fintype.card ι : ℝ) := by
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)

/-- The trace-normalizing scale is positive. -/
theorem traceScale_pos (λ : ι → ℝ) (hλ : ∀ i, 0 < λ i) :
    0 < traceScale λ := by
  unfold traceScale
  exact div_pos (card_real_pos ι) (spectralTrace_pos λ hλ)

/-- The normalized eigenvalues have total mass exactly equal to the dimension. -/
theorem normalized_sum_eq_card (λ : ι → ℝ) (hλ : ∀ i, 0 < λ i) :
    (∑ i, normalizedEigenvalue λ i) = (Fintype.card ι : ℝ) := by
  calc
    (∑ i, normalizedEigenvalue λ i)
        = traceScale λ * spectralTrace λ := by
            simp [normalizedEigenvalue, spectralTrace, ← Finset.mul_sum]
    _ = (Fintype.card ι : ℝ) := by
          unfold traceScale
          field_simp [ne_of_gt (spectralTrace_pos λ hλ)]

/-- The empirical first moment of the normalized eigenvalues is one. -/
theorem normalized_mean_eq_one (λ : ι → ℝ) (hλ : ∀ i, 0 < λ i) :
    (∑ i, normalizedEigenvalue λ i) / (Fintype.card ι : ℝ) = 1 := by
  rw [normalized_sum_eq_card λ hλ]
  exact div_self (ne_of_gt (card_real_pos ι))

/-- The normalized second moment is dimension divided by effective rank. -/
theorem normalized_second_moment_eq_card_div_effectiveRank
    (λ : ι → ℝ) (hλ : ∀ i, 0 < λ i) :
    (∑ i, (normalizedEigenvalue λ i)^2) / (Fintype.card ι : ℝ)
      = (Fintype.card ι : ℝ) / effectiveRank λ := by
  have hsum :
      (∑ i, (((Fintype.card ι : ℝ) / spectralTrace λ) * λ i)^2)
        = ((Fintype.card ι : ℝ) / spectralTrace λ)^2 *
            spectralSecondMoment λ := by
    calc
      (∑ i, (((Fintype.card ι : ℝ) / spectralTrace λ) * λ i)^2)
          = ∑ i, (((Fintype.card ι : ℝ) / spectralTrace λ)^2 * (λ i)^2) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = ((Fintype.card ι : ℝ) / spectralTrace λ)^2 *
            spectralSecondMoment λ := by
              unfold spectralSecondMoment
              rw [← Finset.mul_sum]
  have hc : (Fintype.card ι : ℝ) ≠ 0 :=
    ne_of_gt (card_real_pos ι)
  have hs : spectralTrace λ ≠ 0 :=
    ne_of_gt (spectralTrace_pos λ hλ)
  have hq : spectralSecondMoment λ ≠ 0 :=
    ne_of_gt (spectralSecondMoment_pos λ hλ)
  calc
    (∑ i, (normalizedEigenvalue λ i)^2) / (Fintype.card ι : ℝ)
        = (((Fintype.card ι : ℝ) / spectralTrace λ)^2 *
            spectralSecondMoment λ) / (Fintype.card ι : ℝ) := by
              simp only [normalizedEigenvalue, traceScale]
              exact congrArg (fun x : ℝ => x / (Fintype.card ι : ℝ)) hsum
    _ = (Fintype.card ι : ℝ) /
          ((spectralTrace λ)^2 / spectralSecondMoment λ) := by
            field_simp [hc, hs, hq]
            <;> ring
    _ = (Fintype.card ι : ℝ) / effectiveRank λ := by
            rfl

/-- Explicit effective-rank hypothesis for a finite spectral list. -/
def EffectiveRankAtLeast (ρ : ℝ) (λ : ι → ℝ) : Prop :=
  0 < ρ ∧ ρ * (Fintype.card ι : ℝ) ≤ effectiveRank λ

end NumberTheory.FrontdoorSpecialisation1.WX04Normalization
