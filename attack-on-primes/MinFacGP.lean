import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Topology.Algebra.Order.Field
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
recovery is its zero-temperature/free-energy limit.  The construction is
universal in `N`: it introduces no arithmetic example, project axiom,
sequential factor search, or computational-compression claim.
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

/-- For `N > 1`, the divisor partition function is strictly positive. -/
theorem variance_pos {N : ℕ} (hN : 1 < N) (s : ℝ) :
    0 < variance N s := by
  rw [variance_eq_laplace]
  apply Finset.sum_pos'
  · intro q hq
    exact (Real.exp_pos _).le
  · exact ⟨Nat.minFac N, minFac_mem_divisorSupport hN, Real.exp_pos _⟩

/-- Zero-temperature free energy of the divisor GP. -/
def freeEnergy (N : ℕ) (s : ℝ) : ℝ :=
  -Real.log (variance N s) / (2 * s)

/-- Ground-state-normalized variance. -/
def normalizedVariance (N : ℕ) (s : ℝ) : ℝ :=
  Real.exp (2 * s * (Nat.minFac N : ℝ)) * variance N s

/-- One ground-state-shifted Laplace term. -/
def normalizedTerm (N q : ℕ) (s : ℝ) : ℝ :=
  Real.exp (-(2 * s) * ((q : ℝ) - (Nat.minFac N : ℝ)))

/-- The normalized variance is the finite sum of shifted spectral terms. -/
theorem normalizedVariance_eq_sum (N : ℕ) (s : ℝ) :
    normalizedVariance N s =
      ∑ q ∈ divisorSupport N, normalizedTerm N q s := by
  unfold normalizedVariance
  rw [variance_eq_laplace, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  unfold normalizedTerm
  rw [← Real.exp_add]
  congr 1
  ring

/-- The normalized GP variance is strictly positive for every parameter. -/
theorem normalizedVariance_pos {N : ℕ} (hN : 1 < N) (s : ℝ) :
    0 < normalizedVariance N s := by
  exact mul_pos (Real.exp_pos _) (variance_pos hN s)

/-- The ground-state term is identically one. -/
@[simp] theorem normalizedTerm_minFac (N : ℕ) (s : ℝ) :
    normalizedTerm N (Nat.minFac N) s = 1 := by
  simp [normalizedTerm]

/-- Every shifted spectral term converges to its ground-state indicator. -/
theorem tendsto_normalizedTerm {N q : ℕ}
    (hq : q ∈ divisorSupport N) :
    Tendsto (normalizedTerm N q) atTop
      (𝓝 (if q = Nat.minFac N then (1 : ℝ) else 0)) := by
  by_cases hqm : q = Nat.minFac N
  · subst q
    simpa [normalizedTerm] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1))
  · have hle : Nat.minFac N ≤ q := minFac_le_of_mem_divisorSupport hq
    have hlt : Nat.minFac N < q := by omega
    have hgap : 0 < (q : ℝ) - (Nat.minFac N : ℝ) := by
      exact_mod_cast hlt
    have hscale :
        Tendsto
          (fun s : ℝ =>
            (2 * ((q : ℝ) - (Nat.minFac N : ℝ))) * s)
          atTop atTop :=
      tendsto_id.const_mul_atTop (mul_pos (by norm_num) hgap)
    have hdecay :
        Tendsto
          (fun s : ℝ =>
            Real.exp
              (-((2 * ((q : ℝ) - (Nat.minFac N : ℝ))) * s)))
          atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale
    simpa [normalizedTerm, hqm, Function.comp_def,
      mul_assoc, mul_comm, mul_left_comm] using hdecay

/-- The normalized partition function converges to the unique ground-state mass. -/
theorem normalizedVariance_tendsto_one {N : ℕ} (hN : 1 < N) :
    Tendsto (normalizedVariance N) atTop (𝓝 1) := by
  classical
  have hsum :
      Tendsto
        (fun s : ℝ =>
          ∑ q ∈ divisorSupport N, normalizedTerm N q s)
        atTop
        (𝓝 (∑ q ∈ divisorSupport N,
          if q = Nat.minFac N then (1 : ℝ) else 0)) :=
    tendsto_finsetSum (divisorSupport N)
      (fun q hq => tendsto_normalizedTerm hq)
  have hfun :
      normalizedVariance N =
        (fun s : ℝ =>
          ∑ q ∈ divisorSupport N, normalizedTerm N q s) := by
    funext s
    exact normalizedVariance_eq_sum N s
  rw [hfun]
  simpa [minFac_mem_divisorSupport hN] using hsum

/-- The logarithm of the normalized variance is negligible on the thermal scale. -/
theorem log_normalizedVariance_div_tendsto_zero {N : ℕ} (hN : 1 < N) :
    Tendsto
      (fun s : ℝ => Real.log (normalizedVariance N s) / (2 * s))
      atTop (𝓝 0) := by
  have hlog :
      Tendsto (fun s : ℝ => Real.log (normalizedVariance N s))
        atTop (𝓝 0) := by
    simpa using (normalizedVariance_tendsto_one hN).log
      (show (1 : ℝ) ≠ 0 by norm_num)
  have hscale : Tendsto (fun s : ℝ => 2 * s) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  exact hlog.div_atTop hscale

/-- Exact positive-parameter relation between free energy and normalized variance. -/
theorem freeEnergy_eq_groundState_sub_log_normalized
    {N : ℕ} (hN : 1 < N) {s : ℝ} (hs : s ≠ 0) :
    freeEnergy N s =
      (Nat.minFac N : ℝ) -
        Real.log (normalizedVariance N s) / (2 * s) := by
  have hv : variance N s ≠ 0 := (variance_pos hN s).ne'
  have hlog :
      Real.log (normalizedVariance N s) =
        2 * s * (Nat.minFac N : ℝ) + Real.log (variance N s) := by
    rw [normalizedVariance,
      Real.log_mul (Real.exp_ne_zero _) hv, Real.log_exp]
  have hlogvar :
      Real.log (variance N s) =
        Real.log (normalizedVariance N s) -
          2 * s * (Nat.minFac N : ℝ) := by
    linarith
  unfold freeEnergy
  rw [hlogvar]
  field_simp [hs]
  ring

/-- The GP free energy converges to the least divisor. -/
theorem freeEnergy_tendsto_minFac {N : ℕ} (hN : 1 < N) :
    Tendsto (freeEnergy N) atTop (𝓝 (Nat.minFac N : ℝ)) := by
  have hratio := log_normalizedVariance_div_tendsto_zero hN
  have hmodel :
      Tendsto
        (fun s : ℝ =>
          (Nat.minFac N : ℝ) -
            Real.log (normalizedVariance N s) / (2 * s))
        atTop (𝓝 (Nat.minFac N : ℝ)) := by
    simpa using
      (tendsto_const_nhds.sub hratio)
  have hevent :
      (fun s : ℝ => freeEnergy N s) =ᶠ[atTop]
        (fun s : ℝ =>
          (Nat.minFac N : ℝ) -
            Real.log (normalizedVariance N s) / (2 * s)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact freeEnergy_eq_groundState_sub_log_normalized hN (ne_of_gt hs)
  exact hmodel.congr' hevent.symm

/-- Primary analytical recovery statement. -/
def FreeEnergyRecoversMinFac (N : ℕ) : Prop :=
  Tendsto (freeEnergy N) atTop (𝓝 (Nat.minFac N : ℝ))

/-- Equivalent normalized partition-function target. -/
def NormalizedVarianceRecoversMinFac (N : ℕ) : Prop :=
  Tendsto (normalizedVariance N) atTop (𝓝 1)

/-- The two analytical coordinates packaged without selecting any arithmetic example. -/
def AnalyticMinFacEncoding (N : ℕ) : Prop :=
  FreeEnergyRecoversMinFac N ∧ NormalizedVarianceRecoversMinFac N

/-- Universal analytical closure: every integer above one has the GP encoding. -/
theorem ANALYTIC_MINFAC_ENCODING {N : ℕ} (hN : 1 < N) :
    AnalyticMinFacEncoding N :=
  ⟨freeEnergy_tendsto_minFac hN, normalizedVariance_tendsto_one hN⟩

end Analytic
end MinFacGP
