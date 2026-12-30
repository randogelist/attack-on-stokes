import BUGEAUD_DURAND.PrefixCardinality
import BUGEAUD_DURAND.PrefixProfile

/-! Exact self-similarity of the zero-mode profile under prefix
restriction. Arithmetic discrepancy, not the geometric profile, is
the remaining nonuniform part. -/
namespace BugeaudDurand.PrefixScaling

open scoped BigOperators
open BugeaudDurand.Prefix BugeaudDurand.PrefixCardinality BugeaudDurand.PrefixProfile
open BugeaudDurand.UpperShell BugeaudDurand.EarlyEnvelope BugeaudDurand.WeightedFlow
open BugeaudDurand.EarlyEnvelope

open OMA.S_bugeaud_durand_cantor_irrationality_exponents
open BugeaudDurand.IntrinsicMeasure BugeaudDurand.Boundary

noncomputable section

/-- Zero-mode mass falls by one factor of two per extra digit. -/
theorem BD_expected_prefix_scale {h k m Q c : ℕ} (hh : h ≤ k) (hk : k ≤ m)
    (w : Word h) (a : Word k) :
    (2:ℝ)^(k-h)*prefixExpected (Q := Q) (c := c) hk a =
      prefixExpected (Q := Q) (c := c) (hh.trans hk) w := by
  unfold prefixExpected
  rw [BD_extensions_card hk a,BD_extensions_card (hh.trans hk) w]
  push_cast
  have he : (2:ℝ)^(m-h) = (2:ℝ)^(k-h)*(2:ℝ)^(m-k) := by
    rw [← pow_add]
    congr 1
    omega
  rw [he]
  ring

/-- The expected binary scale is exactly the ternary delta exponent. -/
theorem BD_delta_geometric (n : ℕ) :
    (2:ℝ)^n*(3:ℝ)^(-δ*(n:ℝ)) = 1 := by
  have he := BD_shell_power_identity 1 n
  have he' : (3:ℝ)^(-δ*(n:ℝ)) = ((2:ℝ)^(-1:ℝ))^n := by
    convert he using 1 <;> ring
  rw [he',← mul_pow,Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_one]
  norm_num

theorem BD_expected_prefix_delta {h k m Q c : ℕ} (hh : h ≤ k) (hk : k ≤ m)
    (w : Word h) (a : Word k) :
    prefixExpected (Q := Q) (c := c) hk a =
      (3:ℝ)^(-δ*((k-h:ℕ):ℝ))*prefixExpected (Q := Q) (c := c) (hh.trans hk) w := by
  have hp : (2:ℝ)^(k-h) ≠ 0 := by positivity
  apply (mul_left_cancel₀ hp)
  rw [BD_expected_prefix_scale hh hk w a,← mul_assoc,BD_delta_geometric,one_mul]

/-- Relative arithmetic comparison against the common zero-mode
profile. If the parent profile has a fixed positive fraction of its
zero mode and the descendant is bounded by a fixed multiple, its
first-moment envelope follows at exponent delta. -/
theorem BD_prefix_envelope_of_relative_zero_mode {h k m Q c : ℕ}
    (hh : h ≤ k) (hk : k ≤ m) (w : Word h) (a : Word k)
    (hQ : 1 < Q) (hs : 2*c*(2*Q) < 3^m)
    (L U : ℝ) (hL : 0 < L) (hU : 0 ≤ U)
    (hp : L*prefixExpected (Q := Q) (c := c) (hh.trans hk) w ≤
      prefixExpected (Q := Q) (c := c) (hh.trans hk) w +
        prefixDiscrepancy (Q := Q) (c := c) (hh.trans hk) w)
    (ha : prefixExpected (Q := Q) (c := c) hk a +
      prefixDiscrepancy (Q := Q) (c := c) hk a ≤
        U*prefixExpected (Q := Q) (c := c) hk a) :
    (prefixMass hk (hitMultiplicity Q c) a:ℝ) ≤
      exponentialEnvelope h (U/L) δ k *
        (prefixMass (hh.trans hk) (hitMultiplicity Q c) w:ℝ) := by
  apply BD_prefix_envelope_of_profiles hh hk w a hQ hs
    (prefixExpected (Q := Q) (c := c) (hh.trans hk) w) L U δ hL hU hp
  rw [mul_assoc,← BD_expected_prefix_delta hh hk w a]
  exact ha

#print axioms BD_expected_prefix_scale
#print axioms BD_delta_geometric
#print axioms BD_expected_prefix_delta
#print axioms BD_prefix_envelope_of_relative_zero_mode

end
end BugeaudDurand.PrefixScaling
