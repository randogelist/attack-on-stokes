import MasterPackage.IndependentFixedHeightKernel_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.IndependentFixedHeightInverse

open IndependentPoissonResidueEdges IndependentNormalizedHerglotzEdges
open IndependentFixedHeightKernel

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
For the normalized atomic Cauchy transform, convergence of ONLY the
imaginary samples at n+i*y0 (n natural, y0 fixed positive) is equivalent to
all raw coordinate convergence. The inverse uses strict diagonal dominance
and uniform dyadic tails, not arbitrary boundary interpolation or a limit
as the sampling height tends to zero.
-/

def massDifference (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  encodedMass n (a n) - encodedMass n (b n)

def massSup (a b : ℕ → ℝ) : ℝ :=
  sSup (Set.range (fun n => |massDifference a b n|))

theorem abs_massDifference_le_weight (a b : ℕ → ℝ) (n : ℕ) :
    |massDifference a b n| ≤ 2 * dyadicWeight n := by
  unfold massDifference
  apply abs_le.mpr
  constructor <;> linarith [encodedMass_le n (a n), encodedMass_le n (b n),
    (encodedMass_pos n (a n)).le, (encodedMass_pos n (b n)).le]

theorem abs_massDifference_le_four (a b : ℕ → ℝ) (n : ℕ) :
    |massDifference a b n| ≤ 4 := by
  have ha : encodedMass n (a n) ≤ 4 := by
    simpa using encodedMass_sum_le_four ({n} : Finset ℕ) a
  have hb : encodedMass n (b n) ≤ 4 := by
    simpa using encodedMass_sum_le_four ({n} : Finset ℕ) b
  unfold massDifference
  apply abs_le.mpr
  constructor <;> linarith [(encodedMass_pos n (a n)).le, (encodedMass_pos n (b n)).le]

theorem massSup_bdd (a b : ℕ → ℝ) :
    BddAbove (Set.range (fun n => |massDifference a b n|)) := by
  refine ⟨4, ?_⟩
  rintro x ⟨n, rfl⟩
  exact abs_massDifference_le_four a b n

theorem abs_massDifference_le_sup (a b : ℕ → ℝ) (n : ℕ) :
    |massDifference a b n| ≤ massSup a b :=
  le_csSup (massSup_bdd a b) ⟨n, rfl⟩

theorem massSup_nonneg (a b : ℕ → ℝ) : 0 ≤ massSup a b :=
  (abs_nonneg _).trans (abs_massDifference_le_sup a b 0)

def fixedProbeDifference (a b : ℕ → ℝ) (m : ℕ) : ℝ :=
  encodedPoissonProbe a m fixedHeight - encodedPoissonProbe b m fixedHeight

/-- The diagonal term is exactly the raw encoded mass difference;
the remaining series is the off-diagonal operator. -/
theorem FIXED_PROBE_DIAGONAL_SPLIT (a b : ℕ → ℝ) (m : ℕ) :
    fixedProbeDifference a b m = massDifference a b m +
      ∑' n : ℕ, massDifference a b n * offKernel m n fixedHeight := by
  classical
  have ha := encodedPoisson_summable a m fixedHeight_pos
  have hb := encodedPoisson_summable b m fixedHeight_pos
  have hEq : (fun n => massDifference a b n * poissonKernel m n fixedHeight) =
      (fun n => encodedMass n (a n) * poissonKernel m n fixedHeight -
        encodedMass n (b n) * poissonKernel m n fixedHeight) := by
    funext n
    unfold massDifference
    ring
  have hs : Summable (fun n => massDifference a b n * poissonKernel m n fixedHeight) := by
    rw [hEq]
    exact ha.sub hb
  calc
    fixedProbeDifference a b m =
        ∑' n : ℕ, massDifference a b n * poissonKernel m n fixedHeight := by
      unfold fixedProbeDifference encodedPoissonProbe
      rw [hEq, ha.tsum_sub hb]
    _ = massDifference a b m +
          ∑' n : ℕ, massDifference a b n * offKernel m n fixedHeight := by
      rw [hs.tsum_eq_add_tsum_ite m, poissonKernel_diag m fixedHeight_pos, mul_one]
      congr 1
      apply tsum_congr
      intro n
      by_cases hn : n = m <;> simp [offKernel, hn]

theorem OFF_DIAGONAL_PROBE_ERROR_LE_HALF_SUP (a b : ℕ → ℝ) (m : ℕ) :
    |fixedProbeDifference a b m - massDifference a b m| ≤ massSup a b / 2 := by
  rw [FIXED_PROBE_DIAGONAL_SPLIT]
  have heq : massDifference a b m +
      (∑' n : ℕ, massDifference a b n * offKernel m n fixedHeight) -
        massDifference a b m =
      ∑' n : ℕ, massDifference a b n * offKernel m n fixedHeight := by ring
  rw [heq]
  have hsum := (offKernel_summable m fixedHeight).hasSum.mul_left (massSup a b)
  have hnorm : ‖∑' n : ℕ, massDifference a b n * offKernel m n fixedHeight‖ ≤
      massSup a b * (∑' n, offKernel m n fixedHeight) :=
    tsum_of_norm_bounded hsum (fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (offKernel_nonneg m n fixedHeight)]
      exact mul_le_mul_of_nonneg_right (abs_massDifference_le_sup a b n)
        (offKernel_nonneg m n fixedHeight))
  have hle := mul_le_mul_of_nonneg_left (FIXED_HEIGHT_OFF_DIAGONAL_ROW_BOUND m)
    (massSup_nonneg a b)
  rw [Real.norm_eq_abs] at hnorm
  nlinarith only [hnorm, hle]

theorem MASS_DIFFERENCE_LE_FIXED_PROBE_AND_HALF_SUP (a b : ℕ → ℝ) (m : ℕ) :
    |massDifference a b m| ≤ |fixedProbeDifference a b m| + massSup a b / 2 := by
  have ht := norm_sub_le (fixedProbeDifference a b m)
    (fixedProbeDifference a b m - massDifference a b m)
  have heq : fixedProbeDifference a b m -
      (fixedProbeDifference a b m - massDifference a b m) = massDifference a b m := by ring
  rw [heq] at ht
  simp only [Real.norm_eq_abs] at ht
  exact ht.trans (add_le_add_left (OFF_DIAGONAL_PROBE_ERROR_LE_HALF_SUP a b m) _)

/-- A finite prefix of probe errors controls the entire encoded vector,
as soon as the remaining dyadic mass coordinates are sufficiently small. -/
theorem FIXED_PROBE_FINITE_PREFIX_CONTROL
    (a b : ℕ → ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hTail : ∀ n : ℕ, N ≤ n → 2 * dyadicWeight n ≤ ε / 2)
    (hHead : ∀ n : ℕ, n < N → |fixedProbeDifference a b n| ≤ ε / 4) :
    massSup a b ≤ ε / 2 := by
  by_contra! hbad
  have hSup : massSup a b ≤ ε / 4 + massSup a b / 2 := by
    unfold massSup at ⊢
    apply csSup_le ⟨_, ⟨0, rfl⟩⟩
    rintro x ⟨n, rfl⟩
    by_cases hn : n < N
    · exact (MASS_DIFFERENCE_LE_FIXED_PROBE_AND_HALF_SUP a b n).trans
        (add_le_add_right (hHead n hn) _)
    · have hsmall := (abs_massDifference_le_weight a b n).trans
        (hTail n (le_of_not_gt hn))
      linarith
  linarith

theorem DYADIC_MASS_TAIL (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 * dyadicWeight n ≤ ε / 2 := by
  have hw : Tendsto dyadicWeight atTop (𝓝 (0 : ℝ)) := by
    unfold dyadicWeight
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (by norm_num [Real.norm_eq_abs] : ‖(1 / 2 : ℝ)‖ < 1)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hw) (ε / 4) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (dyadicWeight_pos n)] at h
  linarith

/-- Exact stable inverse for the fixed positive height. -/
theorem FIXED_POISSON_PROBES_TO_RAW_COORDINATES
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (h : ∀ m : ℕ, Tendsto (fun r => encodedPoissonProbe (a r) m fixedHeight)
      atTop (𝓝 (encodedPoissonProbe b m fixedHeight))) :
    ∀ m : ℕ, Tendsto (fun r => a r m) atTop (𝓝 (b m)) := by
  intro m
  apply (ENCODED_MASS_CONVERGENCE_IFF m (fun r => a r m) (b m)).mp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := DYADIC_MASS_TAIL ε hε
  have he : ∀ᶠ r : ℕ in atTop, ∀ n ∈ Finset.range N,
      |fixedProbeDifference (a r) b n| ≤ ε / 4 := by
    apply (eventually_all_finset (Finset.range N)).2
    intro n hn
    obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp (h n)) (ε / 4) (by linarith)
    apply eventually_atTop.2
    refine ⟨R, fun r hr => ?_⟩
    have hh := hR r hr
    rw [Real.dist_eq] at hh
    exact hh.le
  obtain ⟨R, hR⟩ := eventually_atTop.1 he
  refine ⟨R, fun r hr => ?_⟩
  have hsup := FIXED_PROBE_FINITE_PREFIX_CONTROL (a r) b N hε hN
    (fun n hn => hR r hr n (Finset.mem_range.mpr hn))
  have hh := (abs_massDifference_le_sup (a r) b m).trans hsup
  rw [Real.dist_eq]
  change |massDifference (a r) b m| < ε
  linarith

def fixedImagSample (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  (encodedProfile a (Complex.mk (m : ℝ) fixedHeight)).im

/-- All raw coordinates are recoverable from a single horizontal line,
at integer real parts, and using only imaginary parts of the samples. -/
theorem RAW_COORDINATES_IFF_FIXED_IMAG_SAMPLES
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) :
    (∀ n : ℕ, Tendsto (fun r => a r n) atTop (𝓝 (b n))) ↔
      (∀ m : ℕ, Tendsto (fun r => fixedImagSample (a r) m)
        atTop (𝓝 (fixedImagSample b m))) := by
  constructor
  · intro h m
    exact (Complex.continuous_im.tendsto
      (encodedProfile b (Complex.mk (m : ℝ) fixedHeight))).comp
      (COORDINATES_TO_ENCODED_PROFILE a b h (Complex.mk (m : ℝ) fixedHeight))
  · intro h
    apply FIXED_POISSON_PROBES_TO_RAW_COORDINATES a b
    intro m
    have hc : Tendsto (fun _ : ℕ => fixedHeight) atTop (𝓝 fixedHeight) :=
      tendsto_const_nhds
    simpa only [fixedImagSample, ENCODED_POISSON_INTERIOR_READOUT _ m fixedHeight_pos]
      using hc.mul (h m)

#print axioms FIXED_PROBE_DIAGONAL_SPLIT
#print axioms OFF_DIAGONAL_PROBE_ERROR_LE_HALF_SUP
#print axioms FIXED_PROBE_FINITE_PREFIX_CONTROL
#print axioms FIXED_POISSON_PROBES_TO_RAW_COORDINATES
#print axioms RAW_COORDINATES_IFF_FIXED_IMAG_SAMPLES

end MasterPackage.IndependentFixedHeightInverse
