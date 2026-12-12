import KTheta6N.Spine.KTArchMajorants

/-!
Candidate weight/envelope estimates for the actual frozen configuration.
Proof bodies transferred from the adjacent branch; this exact package has not
been externally compiled and audited.
These use the previously audited weight majorant and do not establish the
logarithmic-energy estimate or the configuration bound. No local Lean
execution or new axiom audit has been performed.
-/

open Finset
open scoped BigOperators

namespace KTheta.ConfigurationWeight
noncomputable section

/-- The envelope in the frozen configuration argument is positive at every
positive node. -/
theorem envelope_pos (n : ℕ) {y : ℝ} (hy : 0 < y) :
    0 < KTheta.Stage3.Arch.envelope n y := by
  unfold KTheta.Stage3.Arch.envelope
  have hpi := Real.pi_pos
  positivity

/-- The actual weight divided by the frozen envelope has the exponential
upper bound used in the paper-level configuration estimate. -/
theorem weight_div_envelope_le (n : ℕ) {y : ℝ} (hy : 0 < y) :
    Apery.w y / KTheta.Stage3.Arch.envelope n y ≤
      (1 / Real.pi) * Real.exp (-(2 * Real.pi * y) + (1 / (8*(n:ℝ))) * y) := by
  have he : 0 < KTheta.Stage3.Arch.envelope n y := envelope_pos n hy
  apply (div_le_iff₀ he).2
  have h := KTheta.Stage3.Arch.w_le' hy
  apply h.trans
  unfold KTheta.Stage3.Arch.envelope
  calc
    (1 / Real.pi) * (1 + 2 * Real.pi * y)^5 * Real.exp (-(2 * Real.pi * y)) =
        (1 / Real.pi) * (1 + 2 * Real.pi * y)^5 *
          Real.exp ((-(2 * Real.pi * y) + (1 / (8*(n:ℝ)))*y) +
            (-((1 / (8*(n:ℝ)))*y))) := by congr 2 <;> ring
    _ = (1 / Real.pi) * Real.exp (-(2 * Real.pi * y) + (1 / (8*(n:ℝ)))*y) *
          ((1 + 2 * Real.pi * y)^5 * Real.exp (-((1 / (8*(n:ℝ)))*y))) := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := le_rfl

/-- The logarithmic form of the weight/envelope comparison. -/
theorem log_weight_div_envelope_le (n : ℕ) {y : ℝ} (hy : 0 < y) :
    Real.log (Apery.w y / KTheta.Stage3.Arch.envelope n y) ≤
      -Real.log Real.pi - 2*Real.pi*y + (1 / (8*(n:ℝ)))*y := by
  have hp : 0 < Apery.w y / KTheta.Stage3.Arch.envelope n y :=
    div_pos (Apery.w_pos hy) (envelope_pos n hy)
  have h := Real.log_le_log hp (weight_div_envelope_le n hy)
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    one_div, Real.log_inv] at h
  linarith

/-- Summing the actual weight bounds over the configuration nodes. -/
theorem sum_log_weight_div_envelope_le (n : ℕ) (y : Fin (6*n) → ℝ)
    (hy : ∀ i, 0 < y i) :
    (∑ i, Real.log (Apery.w (y i) / KTheta.Stage3.Arch.envelope n (y i))) ≤
      ∑ i, (-Real.log Real.pi - 2*Real.pi*(y i) +
        (1 / (8*(n:ℝ)))*(y i)) := by
  apply Finset.sum_le_sum
  intro i hi
  exact log_weight_div_envelope_le n (hy i)

end
end KTheta.ConfigurationWeight
