import Frontdoor.Definitions

/-!
# Explicit certificate interfaces for FRONTDOOR

These are propositions packaging proof inputs, not axioms.
The arithmetic certificate is stated for the actual fixed series and prefixes.
The final assembly derives irrationality, nesting, endpoint identifications,
the common member, continuum cardinality, and all dimensions from these inputs.

The native arithmetic, topology, and critical-measure modules contain concrete
certificate constructions for every natural base `b` with `2 ≤ b`.
Native work-check status is recorded separately in `FRONTDOOR_ADMISSION.json`.
-/

namespace NumberTheory.Frontdoor

structure ArithmeticCertificate (b : ℕ) : Prop where
  alphabet_two : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    ∀ j : ℕ, 2 ≤ alphabet b s j
  alphabet_mono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
    ∀ j : ℕ, alphabet b s j ≤ alphabet b t j
  alphabet_zero : ∀ j : ℕ, alphabet b 0 j = 2
  alphabet_one : ∀ j : ℕ, alphabet b 1 j = ratio b j / (j + 3)^2
  anchor_value : value b (fun _ => 1) = alpha b
  localized : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    ∀ c : ℕ → ℕ, Admissible b s c →
      value b c ∈ Set.Ioo (1 / ((b : ℝ) + 1)) (1 / (b : ℝ))
  residual : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    ∀ c : ℕ → ℕ, Admissible b s c → ∀ n : ℕ,
      0 < (denom b n : ℝ) * value b c - (prefixNum b c n : ℝ) ∧
      (denom b n : ℝ) * value b c - (prefixNum b c n : ℝ) ≤
        2 / ((n : ℝ) + 3)^2

/-- Produced by continuous compact coding and the late-digit perturbation
argument in `NativeTopology`. -/
structure TopologyCertificate (b : ℕ) : Prop where
  compact : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → IsCompact (H b s)
  perfect : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Perfect (H b s)

/-- Produced by the cylinder probability, two-scale mass bound, and covers.
It is restricted to interior parameters and contains no dimension premise. -/
structure InteriorMeasureCertificate (b : ℕ) : Prop where
  critical : ∀ s : ℝ, 0 < s → s < 1 →
    0 < MeasureTheory.Measure.hausdorffMeasure s (H b s) ∧
    MeasureTheory.Measure.hausdorffMeasure s (H b s) < ⊤

end NumberTheory.Frontdoor
