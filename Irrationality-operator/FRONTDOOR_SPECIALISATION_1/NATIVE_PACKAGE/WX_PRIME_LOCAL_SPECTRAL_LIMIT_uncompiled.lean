import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.WX_FIXED_PRIME_SCALING_uncompiled

/-!
WX04: exact spectral readout with an explicit positive rescaling input.

The unscaled compactification has the documented collapse obstruction.
The new scale is a hypothesis to be constructed, not an asserted repair.
No existence of a nondegenerate prime-local limit is claimed here.
-/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace NumberTheory.FrontdoorSpecialisation1

open NumberTheory.Frontdoor

def gramSlope (P : PrimeFamily) (W1 : WX_PADIC_RESIDUE_MAP P)
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1) (p : PrimeIndex P) (h : ℕ) :
    Matrix (Fin (W2.dimension p h)) (Fin (W2.dimension p h)) ℝ :=
  coefficientMatrix P W1 W2 p h *
    (coefficientMatrix P W1 W2 p h).transpose

def gramValue (P : PrimeFamily) (W1 : WX_PADIC_RESIDUE_MAP P)
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1) (p : PrimeIndex P) (h : ℕ) :
    Matrix (Fin (W2.dimension p h)) (Fin (W2.dimension p h)) ℝ :=
  coefficientMatrix P W1 W2 p h * beukersMatrix h zetaSeven *
    (coefficientMatrix P W1 W2 p h).transpose

def PositiveQuadratic {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ v : Fin d → ℝ, v ≠ 0 →
    0 < ∑ i : Fin d, ∑ j : Fin d, v i * M i j * v j

def OffInterval (z : ℂ) : Prop :=
  ¬ ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧ z = (t : ℂ)

def baseStieltjes (ν : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, (z-(t : ℂ))⁻¹ ∂ν

/-- Real generalized eigenvalues of (G,M), counted with multiplicity.
These are reciprocals of the positive relative-pencil eigenvalues in
the original B-Tier note. -/
structure SpectralReadout (P : PrimeFamily) (W1 : WX_PADIC_RESIDUE_MAP P)
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1)
    (W3 : WX_FIXED_PRIME_SCALING P W1 W2) where
  eigenvalue : ∀ p n, Fin (W2.dimension p (W3.truncation p n)) → ℝ
  scale : PrimeIndex P → ℕ → ℝ
  scale_pos : ∀ p n, 0 < scale p n
  eigenvalue_pos : ∀ p n i, 0 < eigenvalue p n i
  slope_pos : ∀ p n, PositiveQuadratic (gramSlope P W1 W2 p (W3.truncation p n))
  gram_pos : ∀ p n, PositiveQuadratic (gramValue P W1 W2 p (W3.truncation p n))
  characteristic : ∀ p n (x : ℝ),
    Matrix.det (x • gramSlope P W1 W2 p (W3.truncation p n) -
      gramValue P W1 W2 p (W3.truncation p n)) =
      Matrix.det (gramSlope P W1 W2 p (W3.truncation p n)) *
        ∏ i : Fin (W2.dimension p (W3.truncation p n)), (x-eigenvalue p n i)

def compactifiedNode (P : PrimeFamily) (W1 : WX_PADIC_RESIDUE_MAP P)
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1)
    (W3 : WX_FIXED_PRIME_SCALING P W1 W2)
    (R : SpectralReadout P W1 W2 W3) (p : PrimeIndex P) (n : ℕ)
    (i : Fin (W2.dimension p (W3.truncation p n))) : ℝ :=
  1 / (1 + R.scale p n * R.eigenvalue p n i)

def empiricalMeasure (P : PrimeFamily) (W1 : WX_PADIC_RESIDUE_MAP P)
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1)
    (W3 : WX_FIXED_PRIME_SCALING P W1 W2)
    (R : SpectralReadout P W1 W2 W3) (p : PrimeIndex P) (n : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 / (W2.dimension p (W3.truncation p n) : ℝ)) •
    ∑ i : Fin (W2.dimension p (W3.truncation p n)),
      Measure.dirac (compactifiedNode P W1 W2 W3 R p n i)

structure WX_PRIME_LOCAL_SPECTRAL_LIMIT (P : PrimeFamily)
    (W1 : WX_PADIC_RESIDUE_MAP P) (W2 : WX_KREIN_PADIC_INTERSECTION P W1)
    (W3 : WX_FIXED_PRIME_SCALING P W1 W2) where
  readout : SpectralReadout P W1 W2 W3
  subsequence : PrimeIndex P → ℕ → ℕ
  subsequence_strict : ∀ p, StrictMono (subsequence p)
  measure : PrimeIndex P → Measure ℝ
  probability : ∀ p, IsProbabilityMeasure (measure p)
  support_unit : ∀ p, measure p (Set.Icc (0 : ℝ) 1) = 1
  no_zero_atom : ∀ p, measure p {0} = 0
  weak_limit : ∀ p (f : ℝ → ℝ), Continuous f →
    Tendsto (fun n => ∫ t, f t ∂(empiricalMeasure P W1 W2 W3 readout p
      (subsequence p n))) atTop (nhds (∫ t, f t ∂(measure p)))
  locally_uniform : ∀ p (S : Set ℂ), IsCompact S →
    (∀ z ∈ S, OffInterval z) → ∀ ε : ℝ, 0 < ε →
    ∃ n0 : ℕ, ∀ n ≥ n0, ∀ z ∈ S,
      ‖baseStieltjes (empiricalMeasure P W1 W2 W3 readout p (subsequence p n)) z -
        baseStieltjes (measure p) z‖ < ε
  /- Technical deformation admissibility; prove from the actual digit bounds. -/
  deformation_summable : ∀ (b : ℕ) (s : ℝ), 2 ≤ b → 0 < s → s < 1 →
    ∀ c : DigitCode b s, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Summable (fun j => digitCoefficients b s c j * t^(j+1))
  mass_integrable : ∀ (b : ℕ) (s : ℝ), 2 ≤ b → 0 < s → s < 1 →
    ∀ (c : DigitCode b s) p, Integrable (deformation (digitCoefficients b s c)) (measure p)
  mass_positive : ∀ (b : ℕ) (s : ℝ), 2 ≤ b → 0 < s → s < 1 →
    ∀ (c : DigitCode b s) p, 0 < mass (measure p) (digitCoefficients b s c)
  numerator_integrable : ∀ (b : ℕ) (s : ℝ), 2 ≤ b → 0 < s → s < 1 →
    ∀ (c : DigitCode b s) p z, OffInterval z →
      Integrable (fun t : ℝ => (deformation (digitCoefficients b s c) t : ℂ) /
        (z-(t : ℂ))) (measure p)
  holomorphic_response : ∀ (b : ℕ) (s : ℝ), 2 ≤ b → 0 < s → s < 1 →
    ∀ (c : DigitCode b s) p,
      DifferentiableOn ℂ (responseFamily P measure b s c p) {z | OffInterval z}

end NumberTheory.FrontdoorSpecialisation1
