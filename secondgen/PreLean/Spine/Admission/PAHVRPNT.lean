import PreLean.Spine.Admission.PLinks
import PreLean.Spine.Admission.PAHVRSeries
import Mathlib.Data.Nat.PrimeFin

/-!
# Principal AHVRPNT moment directions separate finite P-gradients

The von Mangoldt weight deletes all atoms away from prime powers. Its support
still contains the infinite set of primes. We recover the weighted atoms
from the positive even shifts and apply A5 on that sparse set.
-/

noncomputable section

namespace Secondgen.Admission

/-- At these shifts the Dirichlet multiplier is exactly the GP monomial. -/
def ahvrEven (r : ℕ) : ℂ := ((2 * r : ℕ) : ℂ)

theorem ahvr_even_hasSum (I : Finset Index) (p : Poly) (r : ℕ) :
    HasSum (fun n => mangoldtBeta I p n * (point n : ℂ) ^ r)
      (PFunctional I p (ahvrTangent (ahvrEven r))) := by
  have hs : -2 < (ahvrEven r).re := by
    rw [ahvrEven, Complex.natCast_re]
    exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)
  refine (ahvr_hasSum I p _ hs).congr_fun ?_
  intro n
  rw [ahvrEven, Complex.cpow_natCast, pow_mul]
  simp only [point, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_natCast, Nat.cast_add, Nat.cast_one]
  rw [one_div, inv_pow, div_eq_mul_inv]

/-- Every GP support point is positive, so discarding the zeroth moment is harmless. -/
private theorem mangoldtBeta_zero_of_even (I : Finset Index) (p : Poly)
    (h : ∀ r : ℕ, PFunctional I p (ahvrTangent (ahvrEven (r + 1))) = 0) :
    ∀ n : ℕ, mangoldtBeta I p n = 0 := by
  let b (n : ℕ) := mangoldtBeta I p n * (point n : ℂ)
  have hb : Summable (fun n => ‖b n‖) := by
    apply summable_norm_iff.mpr
    simpa only [b, pow_one] using (ahvr_even_hasSum I p 1).summable
  have hm (r : ℕ) : (∑' n, b n * (point n : ℂ) ^ r) = 0 := by
    rw [← h r, ← (ahvr_even_hasSum I p (r + 1)).tsum_eq]
    apply tsum_congr
    intro n
    unfold b
    rw [mul_assoc, pow_succ']
  intro n
  have hp : (point n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold point; positivity)
  exact (mul_eq_zero.mp (gp_moment_unique b hb hm n)).resolve_right hp

/-- Testing only s = 2, 4, 6, ... already separates every finite gradient. -/
theorem ahvr_even_vanishing_iff (I : Finset Index) (p : Poly) :
    (∀ r : ℕ, PFunctional I p (ahvrTangent (ahvrEven (r + 1))) = 0) ↔
      ∀ i ∈ I, gradient p i = 0 := by
  constructor
  · intro h
    apply gradient_of_beta_zero_on I p {n | Nat.Prime n} Nat.infinite_setOfPred_prime
    intro n hn
    have hp : Nat.Prime (n + 1) := hn
    have hw : (ArithmeticFunction.vonMangoldt (n + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ArithmeticFunction.vonMangoldt_ne_zero_iff.mpr hp.prime.isPrimePow)
    exact (mul_eq_zero.mp (mangoldtBeta_zero_of_even I p h n)).resolve_left hw
  · intro h r
    unfold PFunctional
    exact Finset.sum_eq_zero fun i hi => by rw [h i hi, zero_mul]

theorem ahvr_vanishing_iff (I : Finset Index) (p : Poly) :
    (∀ s : ℂ, 1 < s.re → PFunctional I p (ahvrTangent s) = 0) ↔
      ∀ i ∈ I, gradient p i = 0 := by
  constructor
  · intro h
    apply (ahvr_even_vanishing_iff I p).mp
    intro r
    apply h
    rw [ahvrEven, Complex.natCast_re]
    exact_mod_cast (show 1 < 2 * (r + 1) by omega)
  · intro h s _
    unfold PFunctional
    exact Finset.sum_eq_zero fun i hi => by rw [h i hi, zero_mul]

/-- The two test families have the same annihilator, despite different weights. -/
theorem ahvr_iff_shifted_vanishing (I : Finset Index) (p : Poly) :
    (∀ s : ℂ, 1 < s.re → PFunctional I p (ahvrTangent s) = 0) ↔
      (∀ r : ℕ, PFunctional I p (shiftedJet r) = 0) :=
  (ahvr_vanishing_iff I p).trans (shifted_vanishing_iff I p).symm

/-- The Euler-germ jet pairing matches the correction exactly when every gradient entry
vanishes. No claim is made that a polynomial relation implies this equality. -/
theorem ahvr_germ_matches_correction_iff (I : Finset Index) (p : Poly) :
    (∀ s : ℂ, 1 < s.re →
      PFunctional I p (ahvrGermJet s) = PFunctional I p (ahvrCorrectionJet s)) ↔
      ∀ i ∈ I, gradient p i = 0 := by
  rw [← ahvr_vanishing_iff]
  apply forall_congr'
  intro s
  apply forall_congr'
  intro hs
  rw [ahvr_euler_pairing I p s (by linarith), sub_eq_zero, eq_comm]

theorem exists_ahvr_nonzero_deriv {I : Finset Index} {p : Poly} (hp : SupportedOn I p)
    (hg : ∃ i ∈ I, gradient p i ≠ 0) :
    ∃ r : ℕ, deriv (fun t : ℂ => MvPolynomial.aeval
      (fun i => zetaJet i + t * ahvrTangent (ahvrEven (r + 1)) i) p) 0 ≠ 0 := by
  obtain ⟨i, hi, hne⟩ := hg
  by_contra h
  apply hne
  refine (ahvr_even_vanishing_iff I p).mp ?_ i hi
  intro r
  by_contra hr
  exact h ⟨r, (pFunctional_hasDerivAt hp _).deriv.trans_ne hr⟩

open AHVR.PrimeReconstruction Filter
open scoped Topology CompactlySupported

/-- AHVR's principal prime-moment reconstruction on a finite family of test functions.
The tests are chosen separately from the half-plane shifts above. -/
theorem ahvr_zero_statistic_limit (I : Finset Index) (p : Poly)
    (f : Index → C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => PFunctional I p (fun i =>
      (weightedStatistic (fun t =>
        (primeMomentResponse (1 : DirichletCharacter ℂ 1) (width X) t).re) (f i) : ℂ)))
      atTop (𝓝 (PFunctional I p (fun i =>
        (zeroStatistic (1 : DirichletCharacter ℂ 1) (f i) : ℂ)))) := by
  unfold PFunctional
  refine tendsto_finsetSum I ?_
  intro i _
  exact tendsto_const_nhds.mul
    (AHVR.principal_zeroCountingMeasure_from_primePowerMoments (f i)).ofReal

end Secondgen.Admission
