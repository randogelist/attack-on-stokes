import AttackOnCollatz.Inputs

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AttackOnCollatz

/-- The finite coupling inequality for a bounded observable.
It does not use Collatz, primality, RH, or any asymptotic premise. -/
theorem weighted_observable_shift_le {ι : Type}
    (s : Finset ι) (w : ι → ℝ) (a b : ι → ℕ) (g : ℕ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hg : BoundedObservable g) :
    |(∑ i ∈ s, w i * g (a i)) - ∑ i ∈ s, w i * g (b i)| ≤
      2 * ∑ i ∈ s, w i * (if a i = b i then 0 else 1) := by
  classical
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  calc
    |∑ i ∈ s, (w i * g (a i) - w i * g (b i))| ≤
        ∑ i ∈ s, |w i * g (a i) - w i * g (b i)| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le s (fun i => w i * g (a i) - w i * g (b i)))
    _ ≤ ∑ i ∈ s, 2 * (w i * (if a i = b i then 0 else 1)) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases he : a i = b i
      · simp [he]
      · have hb : |g (a i) - g (b i)| ≤ 2 := by
          calc
            |g (a i) - g (b i)| = |g (a i) + (-g (b i))| := by
              rw [sub_eq_add_neg]
            _ ≤ |g (a i)| + |-g (b i)| := abs_add_le _ _
            _ ≤ 2 := by
              rw [abs_neg]
              linarith [hg (a i), hg (b i)]
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw i hi), if_neg he, mul_one]
        calc
          w i * |g (a i) - g (b i)| ≤ w i * 2 :=
            mul_le_mul_of_nonneg_left hb (hw i hi)
          _ = 2 * w i := mul_comm _ _

/-- Finite dual L1 bound for two laws. -/
theorem weighted_mass_gap_le {ι : Type}
    (s : Finset ι) (u v f : ι → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    |(∑ i ∈ s, u i * f i) - ∑ i ∈ s, v i * f i| ≤
      ∑ i ∈ s, |u i - v i| := by
  classical
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i ∈ s, (u i * f i - v i * f i)| ≤
        ∑ i ∈ s, |u i * f i - v i * f i| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le s (fun i => u i * f i - v i * f i))
    _ ≤ ∑ i ∈ s, |u i - v i| := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← sub_mul, abs_mul]
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left (hf i) (abs_nonneg (u i - v i)))

/-- The actual prime–integer minimum comparison at one cutoff.
Only the exact finite reindexing identities remain as elementary inputs. -/
theorem finite_minimum_comparison (reindex : FiniteReindexing)
    (X H : ℕ) (hX : 2 ≤ X) (hH : 0 < H)
    (g : ℕ → ℝ) (hg : BoundedObservable g) :
    |primeMean X (fun n => g (orbitMinimum n)) -
      integerMean X (fun n => g (orbitMinimum n))| ≤
      2 * disagreement X H + windowDefect X H := by
  let f : ℕ → ℝ := fun n => g (orbitMinimum n)
  change |primeMean X f - integerMean X f| ≤ _
  have hS : |sourceMean X H f - shiftedMean X H f| ≤
      2 * disagreement X H := by
    simpa only [sourceMean, shiftedMean, disagreement, f] using
      (weighted_observable_shift_le (shiftPairs X H)
        (fun _ => pairWeight X H)
        (fun z => orbitMinimum z.1) (fun z => orbitMinimum (z.1 + z.2)) g
        (by intro i hi; unfold pairWeight; positivity) hg)
  rw [reindex.source X H hX hH f] at hS
  have hW : |shiftedMean X H f - integerMean X f| ≤ windowDefect X H := by
    rw [reindex.window X H hX hH f, reindex.uniform X H hX hH f]
    simpa only [windowDefect] using
      (weighted_mass_gap_le (starts (X + H)) (windowMass X H)
        (uniformMass X) f (fun n => hg (orbitMinimum n)))
  calc
    |primeMean X f - integerMean X f| =
        |(primeMean X f - shiftedMean X H f) +
          (shiftedMean X H f - integerMean X f)| := by
      congr 1 <;> ring
    _ ≤ |primeMean X f - shiftedMean X H f| +
        |shiftedMean X H f - integerMean X f| := abs_add_le _ _
    _ ≤ 2 * disagreement X H + windowDefect X H := add_le_add hS hW

theorem totalVariation_of_controls (reindex : FiniteReindexing)
    (hShift : ShiftDisagreementControl) (hWindow : PrimeWindowControl) :
    TotalVariationBound := by
  obtain ⟨Cs, hCs, Xs, hXs, hs⟩ := hShift
  obtain ⟨Cw, hCw, Xw, hXw, hw⟩ := hWindow
  refine ⟨2 * Cs + Cw, by positivity, max Xs Xw, ?_, ?_⟩
  · exact hXs.trans (le_max_left _ _)
  · intro X hX g hg
    have hxS : Xs ≤ X := (le_max_left _ _).trans hX
    have hxW : Xw ≤ X := (le_max_right _ _).trans hX
    have hx2 : 2 ≤ X := by omega
    have hh : 0 < windowLength X := by unfold windowLength; omega
    calc
      _ ≤ 2 * disagreement X (windowLength X) +
          windowDefect X (windowLength X) :=
        finite_minimum_comparison reindex X (windowLength X) hx2 hh g hg
      _ ≤ 2 * (Cs * rate X) + Cw * rate X :=
        add_le_add (mul_le_mul_of_nonneg_left (hs X hxS) (by norm_num)) (hw X hxW)
      _ = (2 * Cs + Cw) * rate X := by ring

/-- Full receiving theorem; every analytic and finite-reindexing adapter is
visible as a hypothesis. No universal convergence or target axiom. -/
theorem AHVRPNT_COLLATZ_TOTAL_VARIATION_of_rh_inputs
    (hRH : RiemannHypothesis)
    (hCoal : Coalescence2026) (hPrefix : PrefixInput)
    (hSieve : PrimeResidueUpper) (hCount : PrimeCountLower)
    (hSelberg : SelbergFromRH) (hCheb : ChebyshevFromRH)
    (hDynamics : DynamicsAdapter) (hArithmetic : ArithmeticAdapter)
    (hReindex : FiniteReindexing) :
    TotalVariationBound :=
  totalVariation_of_controls hReindex
    (hDynamics hCoal hPrefix hSieve hCount)
    (hArithmetic (hSelberg hRH) (hCheb hRH) hCount)

end AttackOnCollatz
