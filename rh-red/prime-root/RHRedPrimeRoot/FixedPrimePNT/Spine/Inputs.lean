import RHRedPrimeRoot.Spine.Principal
import RHRedPrimeRoot.Spine.Transfer
import KTheta6N.Spine.PNTA_Wiener
import AHVRPrimeRate
import AHVRPNTChecks.GP4D.Spine.Moments

set_option autoImplicit false

namespace RHRedPrimeRoot.FixedPrimePNT

open ArithmeticFunction Finset Filter MeasureTheory
open AHVR.PrimeReconstruction
open scoped Topology

-- AX01. The harmonic estimate in equation (9), with integer cutoffs.
theorem AX01 :
    ∃ C : ℝ, ∀ N : ℕ,
      |(∑ n ∈ Icc 1 N, Λ n / (n : ℝ)) - Real.log (N : ℝ)| ≤ C := by
  simpa only [Nat.coprime_one_right, if_true] using
    RHRedPrimeRoot.principal_harmonic_bound 1

-- AX02. The ordinary PNT, with the exclusive cutoff used by cumsum.
theorem AX02 :
    Tendsto (fun N : ℕ => cumsum Λ N / (N : ℝ)) atTop (𝓝 1) :=
  _root_.WeakPNT

-- AX03. Pole subtraction on a reduced residue class.
theorem AX03 {q a : ℕ} (hq : 1 ≤ q) (ha : Nat.Coprime a q) (hlt : a < q) :
    ∃ G : ℂ → ℂ, ContinuousOn G {s | 1 ≤ s.re} ∧
      Set.EqOn G (fun s =>
        LSeries (fun n => if n % q = a then Λ n else 0) s -
        1 / ((Nat.totient q) * (s - 1))) {s | 1 < s.re} :=
  _root_.WeakPNT_AP_prelim hq ha hlt

-- AX04. Cost of removing proper prime powers.
theorem AX04 (q a : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    |RHRedWeakPNT.psiAP q a x - RHRedWeakPNT.thetaAP q a x| ≤
      2 * Real.sqrt x * Real.log x :=
  RHRedPrimeRoot.primePowerError q a hx

-- AX05. Finite Abel summation applies to the deformed coefficients.
theorem AX05 (c : ℕ → ℂ) (hc : c 0 = 0) (X : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (∑ n ∈ range (X + 1), LSeries.term c s n) =
      (X : ℂ) ^ (-s) * (∑ n ∈ Icc 0 X, c n) -
        ∫ t in Set.Ioc (1 : ℝ) X,
          (deriv (fun u : ℝ => (u : ℂ) ^ (-s)) t) *
            ∑ n ∈ Icc 0 ⌊t⌋₊, c n :=
  finite_dirichlet_partial_summation c hc X hs

-- AX06. Absolute convergence of logarithmic moments.
theorem AX06 {q : ℕ} (χ : DirichletCharacter ℂ q)
    (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖LSeries.term (logWeightedCoeff χ k) s n‖) :=
  primePowerMoment_summable_norm χ k hs

-- AX07. Identification of the normalizing moment.
theorem AX07 {q : ℕ} (χ : DirichletCharacter ℂ q)
    (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (LSeries.term (logWeightedCoeff χ k) s) (primePowerMoment χ k s) :=
  hasSum_primePowerMoment χ k hs

-- AX08. The principal zeroth moment.
theorem AX08 {s : ℂ} (hs : 1 < s.re) :
    primePowerMoment (1 : DirichletCharacter ℂ 1) 0 s =
      -deriv riemannZeta s / riemannZeta s :=
  GP4D.moment_zero_principal hs

-- AX09. The sign of the k-th derivative.
theorem AX09 {q : ℕ} (χ : DirichletCharacter ℂ q)
    (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    iteratedDeriv k (primePowerMoment χ 0) s =
      (-1 : ℂ) ^ k * primePowerMoment χ k s :=
  GP4D.deriv_moment_zero χ k hs

-- AX10. Take b n = H (5 * J n) - 1 for the fixed-prime numerator.
theorem AX10 (b : ℕ → ℂ) (hb : ∀ n, ‖b n‖ ≤ 1)
    (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => b n * LSeries.term
      (logWeightedCoeff (1 : DirichletCharacter ℂ 1) k) s n) := by
  refine Summable.of_norm_bounded (AX06 (1 : DirichletCharacter ℂ 1) k hs) ?_
  intro n
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb n)

end RHRedPrimeRoot.FixedPrimePNT
