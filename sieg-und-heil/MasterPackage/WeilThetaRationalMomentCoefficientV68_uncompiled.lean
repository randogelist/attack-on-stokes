import MasterPackage.WeilThetaGaussianCanonicalScalesV63_uncompiled
import MasterPackage.WeilThetaGaussianRationalNodesV57_uncompiled
import MasterPackage.WeilThetaMomentQuadratureV52_uncompiled
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section

namespace MasterPackage.WeilThetaRationalMomentCoefficientV68

open MasterPackage.WeilThetaGaussianCanonicalScalesV63
open MasterPackage.WeilThetaGaussianRationalNodesV57
open MasterPackage.WeilThetaMomentQuadratureV52
open MasterPackage.WeilThetaMomentDerivativeV53

/-!
SOURCE ONLY — UNCOMPILED.

Each V57 node midpoint is literally the coercion of a rational
midpoint. The V48 unit quadrature uses the rational mesh weight 1/J.
Therefore every V63 moment coefficient is exactly rational.

This file defines the rational coefficient by the finite sum of
rational midpoints divided by J, and proves that its complex coercion
equals the actual theta-moment table coefficient. This is stronger
than an interval statement: it identifies the exact algebraic form of
the finite approximant coefficients and removes the need for any
complex numerical evaluation when building its polynomial.

The finite theta polynomial at a rational contour point consequently
has rational real and imaginary parts; a subsequent module will
evaluate it in the explicit Gaussian-rational arithmetic model.
-/

/-- Rational midpoint of one V57 Gaussian node interval. -/
def rationalNodeMidpoint
    {T : ℝ} {N k J : ℕ}
    (P : GaussianNodeIntervalTable T N k J)
    (j : ℕ) (hj : j<J) : ℚ :=
  ((P.node j hj).lower+(P.node j hj).upper)/2

theorem rationalNodeMidpoint_cast
    {T : ℝ} {N k J : ℕ}
    (P : GaussianNodeIntervalTable T N k J)
    (j : ℕ) (hj : j<J) :
    ((rationalNodeMidpoint P j hj:ℚ):ℝ)=
      (P.node j hj).midpoint := by
  rfl

theorem rationalNodeMidpoint_complex
    {T : ℝ} {N k J : ℕ}
    (P : GaussianNodeIntervalTable T N k J)
    (j : ℕ) (hj : j<J) :
    (P.midpointValue j hj:ℂ)=
      (rationalNodeMidpoint P j hj:ℚ) := by
  change ((P.node j hj).midpoint:ℂ)=_
  unfold rationalNodeMidpoint GaussianNodeRationalInterval.midpoint
  norm_cast

/-- Rational sum of all finite Gaussian node midpoints, with the
    V48 left-mesh weight 1/J. -/
def rationalMomentCoefficient
    {T : ℝ} {N k J : ℕ}
    (P : GaussianNodeIntervalTable T N k J) : ℚ :=
  ∑ j ∈ Finset.range J,
    (if hj : j<J then rationalNodeMidpoint P j hj else 0)/(J:ℚ)

theorem rationalMomentCoefficient_nonneg
    {T : ℝ} {N k J : ℕ}
    (P : GaussianNodeIntervalTable T N k J)
    (hJ : 0<J) (hT : 1≤T) :
    0≤rationalMomentCoefficient P := by
  unfold rationalMomentCoefficient
  apply Finset.sum_nonneg
  intro j hj
  by_cases h : j<J
  · simp [h]
    unfold rationalNodeMidpoint
    have hnode := (P.node j h).lower_le_value
    have hzero : (P.node j h).lower_nonneg := by
      exact (by
        have hreal : (0:ℝ)≤((P.node j h).lower:ℚ) :=
          le_trans (by positivity) hnode
        exact_mod_cast hreal)
    have hupper : 0≤(P.node j h).upper :=
      le_trans hzero (P.node j h).ordered
    positivity
  · simp [h]

/-- Every generated unit-quadrature coefficient is the coercion of
    its exact rational midpoint sum. -/
theorem RATIONAL_MOMENT_COEFFICIENT_EQ
    {T : ℝ} {N k J : ℕ}
    (P : GaussianNodeIntervalTable T N k J)
    (hT : 1≤T) (hJ : 0<J) :
    (P.toCertifiedMomentQuadrature hT hJ).toMomentEntry.coefficient =
      (rationalMomentCoefficient P:ℚ) := by
  have hJr : (J:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hJ)
  have hJq : (J:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hJ)
  unfold MomentEntry.coefficient CertifiedMomentQuadrature.toMomentEntry
    GaussianNodeIntervalTable.toCertifiedMomentQuadrature
  change unitQuadrature J
      (fun j => if hj : j<J then P.midpointValue j hj else 0) = _
  unfold unitQuadrature rationalMomentCoefficient
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j<J := Finset.mem_range.mp hj
  simp only [dif_pos hj']
  rw [rationalNodeMidpoint_complex]
  · simp only [one_div,smul_eq_mul]
    norm_cast
    field_simp [hJr,hJq]
    <;> ring
  · exact hj'

/-- Rational coefficient of every retained moment in a generated
    all-moment interval table. -/
def rationalMomentCoefficientTable
    {T : ℝ} {N K J : ℕ}
    (P : GaussianThetaNodeIntervalTables T N K J)
    (k : ℕ) (hk : k<K) : ℚ :=
  rationalMomentCoefficient (P.moment k hk)

/-- Exact equality between the table's complex coefficient and its
    rational readback. -/
theorem RATIONAL_THETA_MOMENT_TABLE_COEFFICIENT
    {T : ℝ} {N K J : ℕ}
    (P : GaussianThetaNodeIntervalTables T N K J)
    (hT : 1≤T) (hJ : 0<J)
    (k : ℕ) (hk : k<K) :
    (P.toThetaMomentTable hT hJ).coefficient k =
      (rationalMomentCoefficientTable P k hk:ℚ) := by
  have h := RATIONAL_MOMENT_COEFFICIENT_EQ (P.moment k hk) hT hJ
  simpa [rationalMomentCoefficientTable,
    GaussianThetaNodeIntervalTable.toCertifiedMomentQuadrature,
    GaussianThetaNodeIntervalTables.toThetaMomentTable,
    GaussianThetaNodeIntervalTables.toCertifiedThetaMomentTable,
    ThetaMomentTable.coefficient,CertifiedThetaMomentTable.toThetaMomentTable,
    CertifiedMomentQuadrature.toMomentEntry, MomentEntry.coefficient] using h

/-- Apply the exact rational coefficient readback to V63's canonical
    table constructor. -/
theorem AUTO_GAUSSIAN_THETA_COEFFICIENT_IS_RATIONAL
    (T : ℚ) (N K J p Nlog : ℕ)
    (hT : 1≤T) (hJ : 0<J)
    (k : ℕ) (hk : k<K) :
    ∃ q : ℚ,
      (autoGaussianThetaMomentTable T N K J p Nlog hT hJ).coefficient k=q := by
  refine ⟨rationalMomentCoefficientTable
    (autoGaussianThetaNodeIntervalTables T N K J p Nlog hT hJ) k hk,?⟩
  exact RATIONAL_THETA_MOMENT_TABLE_COEFFICIENT
    (autoGaussianThetaNodeIntervalTables T N K J p Nlog hT hJ)
    (by exact_mod_cast hT) hJ k hk

end MasterPackage.WeilThetaRationalMomentCoefficientV68

#print axioms MasterPackage.WeilThetaRationalMomentCoefficientV68.RATIONAL_MOMENT_COEFFICIENT_EQ
#print axioms MasterPackage.WeilThetaRationalMomentCoefficientV68.RATIONAL_THETA_MOMENT_TABLE_COEFFICIENT
#print axioms MasterPackage.WeilThetaRationalMomentCoefficientV68.AUTO_GAUSSIAN_THETA_COEFFICIENT_IS_RATIONAL
