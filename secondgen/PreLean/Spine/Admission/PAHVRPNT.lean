import PreLean.Spine.Admission.PAHVRFinite
import PreLean.Spine.Admission.PAHVRKernel
import PreLean.Spine.Admission.PAHVRWindow

/-!
# Reconstructing the P-functional from the principal AHVR spectrum

For real s ≥ 0 the k-th shifted argument s + 2k + 3 lies strictly above 3/2.
This lets us evaluate every logarithmic derivative by an absolutely summable
Poisson kernel jet and pass to explicit compact tests of the analytic zeros.
-/
noncomputable section

namespace Secondgen.Admission
open Filter AHVR.PrimeReconstruction
open scoped Topology CompactlySupported

def ahvrArgument (s : ℝ) (i : Index) : ℝ := s + ((2 * i.1 + 3 : ℕ) : ℝ)

theorem ahvrArgument_gt {s : ℝ} (hs : 0 ≤ s) (i : Index) :
    3 / 2 < ahvrArgument s i := by
  unfold ahvrArgument
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) i.1]

/-- Every occurrence of an ordinate contributes, including repetitions. -/
def ahvrSpectralJet (s : ℝ) (i : Index) : ℂ :=
  ((∑' j, ahvrKernel i.2 (ahvrArgument s i) (AHVR.xiOrdinate j) : ℝ) : ℂ)

theorem ahvrSpectralJet_eq_germ (s : ℝ) (hs : 0 ≤ s) :
    ahvrSpectralJet s = ahvrGermJet (s : ℂ) := by
  funext i
  have hx := ahvrArgument_gt hs i
  unfold ahvrSpectralJet
  rw [← ahvrTrace_eq_kernel_sum AHVR.principal_character_ahvr i.2 hx,
    ahvrTrace_jet AHVR.principal_character_ahvr i.2 (by linarith : 1 < ahvrArgument s i)]
  simp only [ahvrGermJet, ahvrArgument, Complex.ofReal_add, Complex.ofReal_natCast]

/-- Correction minus the actual multiplicity-indexed Poisson sums. -/
def ahvrSpectralResponse (I : Finset Index) (p : Poly) (s : ℝ) : ℂ :=
  PFunctional I p (ahvrCorrectionJet s) - PFunctional I p (ahvrSpectralJet s)

theorem ahvr_spectral_eq_moment (I : Finset Index) (p : Poly) (s : ℝ) (hs : 0 ≤ s) :
    ahvrSpectralResponse I p s = PFunctional I p (ahvrTangent s) := by
  have h : -2 < (s : ℂ).re := by rw [Complex.ofReal_re]; linarith
  rw [ahvrSpectralResponse, ahvrSpectralJet_eq_germ s hs, ahvr_euler_pairing I p s h]

theorem ahvr_spectral_hasSum (I : Finset Index) (p : Poly) (s : ℝ) (hs : 0 ≤ s) :
    HasSum (fun n : ℕ => mangoldtBeta I p n / (((n + 1 : ℕ) : ℂ) ^ (s : ℂ)))
      (ahvrSpectralResponse I p s) := by
  rw [ahvr_spectral_eq_moment I p s hs]
  exact ahvr_hasSum I p s (by rw [Complex.ofReal_re]; linarith)

/-- A jet-specific test equal to the full kernel on [-R,R] and zero outside [-R-1,R+1]. -/
def ahvrZeroTest (s : ℝ) (hs : 0 ≤ s) (R : ℕ) (i : Index) : C_c(ℝ, ℝ) :=
  ahvrWindow (ahvrKernel i.2 (ahvrArgument s i))
    (ahvrKernel_continuous i.2 (ahvrArgument_gt hs i)) R

def ahvrWindowResponse (I : Finset Index) (p : Poly) (s : ℝ) (hs : 0 ≤ s) (R : ℕ) : ℂ :=
  PFunctional I p (ahvrCorrectionJet s) - PFunctional I p (fun i =>
    (zeroStatistic (1 : DirichletCharacter ℂ 1) (ahvrZeroTest s hs R i) : ℂ))

/-- The windowed zero statistics recover the arithmetic response as R grows. -/
theorem ahvr_window_response_limit (I : Finset Index) (p : Poly) (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (ahvrWindowResponse I p s hs) atTop (𝓝 (PFunctional I p (ahvrTangent s))) := by
  rw [← ahvr_spectral_eq_moment I p s hs]
  unfold ahvrWindowResponse ahvrSpectralResponse PFunctional
  apply Tendsto.sub tendsto_const_nhds
  refine tendsto_finsetSum I ?_
  intro i _
  have hx := ahvrArgument_gt hs i
  exact tendsto_const_nhds.mul (ahvrWindow_limit (ahvrKernel i.2 (ahvrArgument s i))
    (ahvrKernel_continuous i.2 hx)
    (ahvrKernel_summable AHVR.principal_character_ahvr i.2 hx).norm).ofReal

/-- A fixed finite set of real spectral samples suffices for every p on I. -/
theorem exists_ahvr_spectral_cutoff (I : Finset Index) :
    ∃ N : ℕ, ∀ p : Poly,
      (∀ r : ℕ, r < N → ahvrSpectralResponse I p ((2 * (r + 1) : ℕ) : ℝ) = 0) ↔
      ∀ i ∈ I, gradient p i = 0 := by
  obtain ⟨N, hN⟩ := exists_ahvr_cutoff I
  refine ⟨N, fun p => ?_⟩
  rw [← hN p]
  apply forall_congr'
  intro r
  rw [ahvr_spectral_eq_moment _ _ _ (Nat.cast_nonneg _), Complex.ofReal_natCast, ahvrEven]

/-- The first N positive even shifts recover any direction from the full zero sums. -/
theorem exists_ahvr_spectral_reconstruction (I : Finset Index) :
    ∃ N : ℕ, ∀ h : Index → ℂ, ∃ a : Fin N → ℂ, ∀ p : Poly,
      PFunctional I p h = ∑ r : Fin N, a r *
        ahvrSpectralResponse I p ((2 * (r.val + 1) : ℕ) : ℝ) := by
  obtain ⟨N, hN⟩ := exists_ahvr_reconstruction I
  refine ⟨N, fun h => ?_⟩
  obtain ⟨a, ha⟩ := hN h
  refine ⟨a, fun p => ?_⟩
  rw [ha p]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [ahvr_spectral_eq_moment _ _ _ (Nat.cast_nonneg _), Complex.ofReal_natCast, ahvrEven]

/-- Recover any differential pairing from a fixed finite family of windowed zero
statistics and the explicit correction. N depends only on I and the coefficients
depend only on I and the direction, never on the polynomial. -/
theorem exists_ahvr_window_reconstruction (I : Finset Index) :
    ∃ N : ℕ, ∀ h : Index → ℂ, ∃ a : Fin N → ℂ, ∀ p : Poly,
      Tendsto (fun R : ℕ => ∑ r : Fin N, a r *
        ahvrWindowResponse I p ((2 * (r.val + 1) : ℕ) : ℝ) (Nat.cast_nonneg _) R)
        atTop (𝓝 (PFunctional I p h)) := by
  obtain ⟨N, hN⟩ := exists_ahvr_reconstruction I
  refine ⟨N, fun h => ?_⟩
  obtain ⟨a, ha⟩ := hN h
  refine ⟨a, fun p => ?_⟩
  rw [ha p]
  refine tendsto_finsetSum _ ?_
  intro r _
  apply tendsto_const_nhds.mul
  simpa only [Complex.ofReal_natCast, ahvrEven] using
    (ahvr_window_response_limit I p ((2 * (r.val + 1) : ℕ) : ℝ) (Nat.cast_nonneg _))

end Secondgen.Admission
