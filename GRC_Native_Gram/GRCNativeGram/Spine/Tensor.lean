import RamanujansPackage.Spine.AX02_RS_QuadraticReadout
import LanglandsAssembly.SoftATierExactPLSISatakeGramEnergy

/-!
# The shared Satake tensor

The power sums of the entries below give the Rankin–Selberg trace energies.
Two norm sums on exactly these entries give the balanced Gram value.
These finite identities allow repeated parameters and arbitrary radii.
They do not require a realization of automorphic representations.
-/

set_option autoImplicit false
noncomputable section

namespace GRCNativeGram

open scoped BigOperators ComplexConjugate
open LanglandsAssembly.PoissonLelongTopLevel
open LanglandsAssembly.SoftATierExactPLSIBalancedMomentCompleteness
open LanglandsAssembly.SoftATierExactPLSIBalancedMomentAmplification
open RamanujansPackage

def tensorEntry (S : SatakeDatum) (i j : Fin S.rank) : ℂ :=
  S.alpha i * conj (S.alpha j)

/-- Each squared trace is the corresponding tensor power sum. -/
theorem TRACE_ENERGY_AS_TENSOR (S : SatakeDatum) (k : ℕ) :
    (traceEnergy S k : ℂ) =
      ∑ i : Fin S.rank, ∑ j : Fin S.rank, tensorEntry S i j ^ k := by
  unfold traceEnergy
  rw [Complex.sq_norm, ← Complex.mul_conj]
  simp only [tensorEntry, map_sum, map_pow, Finset.sum_mul, Finset.mul_sum, mul_pow]
  rw [Finset.sum_comm]

/-- At represented prime powers the arithmetic input is precisely the
quadratic readout hypothesis of RamanujansPackage. -/
theorem RS_COEFFICIENT_AS_TENSOR {F : RSFamily} (h : RSQuadraticReadout F)
    (π : F.Representation) (v : F.Place π) (k : ℕ) (hk : 1 ≤ k) :
    ((F.datum π).coeff (F.prime π v ^ k) : ℂ) =
      (∑ i : Fin (F.satake π v).rank, ∑ j : Fin (F.satake π v).rank,
        tensorEntry (F.satake π v) i j ^ k) * (Real.log (F.prime π v : ℝ) : ℂ) := by
  rw [h π v k hk, Complex.ofReal_mul, TRACE_ENERGY_AS_TENSOR]

def tensorMass (S : SatakeDatum) : ℝ :=
  Real.sqrt (∑ i : Fin S.rank, ∑ j : Fin S.rank, ‖tensorEntry S i j‖ ^ 2) +
  Real.sqrt (∑ i : Fin S.rank, ∑ j : Fin S.rank, (‖tensorEntry S i j‖⁻¹) ^ 2)

private theorem sqrt_outer_sq {n : ℕ} (a : Fin n → ℝ) :
    Real.sqrt (∑ i, ∑ j, (a i * a j) ^ 2) = ∑ i, (a i) ^ 2 := by
  have h : (∑ i, ∑ j, (a i * a j) ^ 2) = (∑ i, (a i) ^ 2) ^ 2 := by
    rw [pow_two (∑ i, (a i) ^ 2), Finset.sum_mul]
    simp only [mul_pow, Finset.mul_sum]
  rw [h]
  exact Real.sqrt_sq (Finset.sum_nonneg fun i _ => sq_nonneg (a i))

theorem TENSOR_MASS_EQ_POWER_ONE (S : SatakeDatum) :
    tensorMass S = satakeBalancedPowerMass S 1 := by
  simp only [tensorMass, tensorEntry, norm_mul, Complex.norm_conj, mul_inv,
    satakeBalancedPowerMass, mul_one, Finset.sum_add_distrib]
  rw [sqrt_outer_sq (fun i : Fin S.rank => ‖S.alpha i‖),
      sqrt_outer_sq (fun i : Fin S.rank => ‖S.alpha i‖⁻¹)]

/-- The tensor norm identity of BX15. Newton reconstruction from a
truncated coefficient sequence is a separate step. -/
theorem BX15_TENSOR_BALANCED_ENERGY (S : SatakeDatum) :
    satakeBalancedEnergy S = tensorMass S - 2 * (S.rank : ℝ) := by
  rw [TENSOR_MASS_EQ_POWER_ONE, SATAKE_BALANCED_POWER_MASS_ONE_IDENTITY]
  ring

end GRCNativeGram
