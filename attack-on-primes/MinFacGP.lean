import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic

/-!
# Analytic GP encoding of `Nat.minFac`

This module is parameter-free and contains no record-prime specialization.
For every integer `N > 1`, its nontrivial divisors form a finite spectrum.
The least spectral point is exactly `Nat.minFac N`.

The spectrum is embedded into the exponential feature family

  phi_s(q) = exp (-s q),

and therefore into the finite Gram kernel

  K_N(s,t) = sum_{q | N, q >= 2} phi_s(q) phi_t(q).

The diagonal `K_N(s,s)` is the divisor partition function.  The analytical
recovery target is its zero-temperature/free-energy limit.  The present file
formalizes the exact spectrum, its ground state, the Gram factorization and
the target limit propositions.  It introduces no arithmetic example, no
project axiom and no computational-compression claim.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open Filter

namespace MinFacGP

/-- A nontrivial divisor of `N`. -/
def DivisorHit (N q : ℕ) : Prop :=
  2 ≤ q ∧ q ∣ N

/-- Finite nontrivial-divisor spectrum. -/
def divisorSupport (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter fun q => q ∣ N

@[simp] theorem mem_divisorSupport {N q : ℕ} :
    q ∈ divisorSupport N ↔ (2 ≤ q ∧ q ≤ N) ∧ q ∣ N := by
  simp [divisorSupport]

/-- For `N > 1`, finite-support membership is exactly nontrivial divisibility. -/
theorem mem_divisorSupport_iff_hit {N q : ℕ} (hN : 1 < N) :
    q ∈ divisorSupport N ↔ DivisorHit N q := by
  constructor
  · intro hq
    have h := mem_divisorSupport.mp hq
    exact ⟨h.1.1, h.2⟩
  · intro hq
    apply mem_divisorSupport.mpr
    exact ⟨⟨hq.1, Nat.le_of_dvd (by omega) hq.2⟩, hq.2⟩

/-- `Nat.minFac N` belongs to the nontrivial-divisor spectrum. -/
theorem minFac_mem_divisorSupport {N : ℕ} (hN : 1 < N) :
    Nat.minFac N ∈ divisorSupport N := by
  apply (mem_divisorSupport_iff_hit hN).mpr
  exact ⟨(Nat.minFac_prime (by omega)).two_le, Nat.minFac_dvd N⟩

/-- Every spectral point lies above the least factor. -/
theorem minFac_le_of_mem_divisorSupport {N q : ℕ}
    (hq : q ∈ divisorSupport N) : Nat.minFac N ≤ q := by
  have h := mem_divisorSupport.mp hq
  exact Nat.minFac_le_of_dvd h.1.1 h.2

/-- Abstract finite-spectrum ground-state predicate. -/
def IsGroundState (S : Finset ℕ) (q : ℕ) : Prop :=
  q ∈ S ∧ ∀ m ∈ S, q ≤ m

/-- The arithmetic least factor is exactly the ground state of the divisor spectrum. -/
theorem minFac_is_groundState {N : ℕ} (hN : 1 < N) :
    IsGroundState (divisorSupport N) (Nat.minFac N) := by
  refine ⟨minFac_mem_divisorSupport hN, ?_⟩
  intro q hq
  exact minFac_le_of_mem_divisorSupport hq

/-- Reversible, example-free spectral characterization of `Nat.minFac`. -/
theorem MINFAC_EQ_IFF_DIVISOR_GP_GROUND_STATE {N q : ℕ} (hN : 1 < N) :
    q = Nat.minFac N ↔ IsGroundState (divisorSupport N) q := by
  constructor
  · rintro rfl
    exact minFac_is_groundState hN
  · intro hq
    have hmin_le : Nat.minFac N ≤ q :=
      minFac_le_of_mem_divisorSupport hq.1
    have hq_le : q ≤ Nat.minFac N :=
      hq.2 _ (minFac_mem_divisorSupport hN)
    exact le_antisymm hq_le hmin_le

namespace Analytic

/-- Exponential feature indexed by the arithmetic spectral point `q`. -/
def feature (s : ℝ) (q : ℕ) : ℝ :=
  Real.exp (-s * (q : ℝ))

/-- Finite positive Gram kernel associated with the divisor spectrum. -/
def kernel (N : ℕ) (s t : ℝ) : ℝ :=
  ∑ q ∈ divisorSupport N, feature s q * feature t q

/-- GP variance / divisor partition function. -/
def variance (N : ℕ) (s : ℝ) : ℝ :=
  kernel N s s

/-- The feature product is the Laplace weight at `s+t`. -/
theorem feature_mul (s t : ℝ) (q : ℕ) :
    feature s q * feature t q =
      Real.exp (-(s + t) * (q : ℝ)) := by
  unfold feature
  rw [← Real.exp_add]
  apply congrArg Real.exp
  ring

/-- Explicit Laplace-transform form of the GP covariance kernel. -/
theorem kernel_eq_laplace (N : ℕ) (s t : ℝ) :
    kernel N s t =
      ∑ q ∈ divisorSupport N, Real.exp (-(s + t) * (q : ℝ)) := by
  apply Finset.sum_congr rfl
  intro q hq
  exact feature_mul s t q

/-- Symmetry of the covariance kernel. -/
theorem kernel_symm (N : ℕ) (s t : ℝ) :
    kernel N s t = kernel N t s := by
  unfold kernel
  apply Finset.sum_congr rfl
  intro q hq
  rw [mul_comm]

/-- Variance is a finite sum of feature squares. -/
theorem variance_eq_sum_sq (N : ℕ) (s : ℝ) :
    variance N s = ∑ q ∈ divisorSupport N, (feature s q) ^ 2 := by
  simp [variance, kernel, pow_two]

/-- The GP variance is nonnegative. -/
theorem variance_nonneg (N : ℕ) (s : ℝ) :
    0 ≤ variance N s := by
  rw [variance_eq_sum_sq]
  exact Finset.sum_nonneg fun q hq => sq_nonneg (feature s q)

/-- Laplace form of the variance. -/
theorem variance_eq_laplace (N : ℕ) (s : ℝ) :
    variance N s =
      ∑ q ∈ divisorSupport N, Real.exp (-(2 * s) * (q : ℝ)) := by
  rw [variance, kernel_eq_laplace]
  apply Finset.sum_congr rfl
  intro q hq
  congr 1
  ring

/-- Zero-temperature free energy of the divisor GP. -/
def freeEnergy (N : ℕ) (s : ℝ) : ℝ :=
  -Real.log (variance N s) / (2 * s)

/-- Ground-state-normalized variance. -/
def normalizedVariance (N : ℕ) (s : ℝ) : ℝ :=
  Real.exp (2 * s * (Nat.minFac N : ℝ)) * variance N s

/-- Primary analytical recovery statement.

For `N > 1`, this proposition says that the GP free energy converges to the
least divisor.  Its finite-spectrum proof is recorded in the accompanying
B-Tier analysis and is deliberately separated from any concrete integer. -/
def FreeEnergyRecoversMinFac (N : ℕ) : Prop :=
  Tendsto (freeEnergy N) atTop (𝓝 (Nat.minFac N : ℝ))

/-- Equivalent normalized partition-function target. -/
def NormalizedVarianceRecoversMinFac (N : ℕ) : Prop :=
  Tendsto (normalizedVariance N) atTop (𝓝 1)

/-- The two analytical targets packaged without selecting any arithmetic example. -/
def AnalyticMinFacEncoding (N : ℕ) : Prop :=
  FreeEnergyRecoversMinFac N ∧ NormalizedVarianceRecoversMinFac N

end Analytic
end MinFacGP
