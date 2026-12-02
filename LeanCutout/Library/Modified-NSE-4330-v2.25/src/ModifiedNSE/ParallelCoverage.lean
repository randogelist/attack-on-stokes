import ModifiedNSE.NativeCoverage
import Emperor.Linear
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Native Fourier classes on which every projected nonlinear convolution
vanishes term by term. Frequencies, amplitudes and viscosity are unrestricted
apart from the stated polarization and positive viscosity. -/

set_option autoImplicit false

noncomputable section
namespace ModifiedNSE.ParallelCoverage

open Set SingularClosure
open scoped BigOperators

/-- Every active advected component is orthogonal, through its wave vector,
to the polarization of each advecting Fourier mode. -/
def TransportOrthogonal (c : FourierCoeff) : Prop :=
  ∀ (p q : Frequency) (i : Fin 3), transportFrequencyPairing c p q * c q i = 0

def ParallelData (a : Field) : Prop := TransportOrthogonal (datumFourierCoeff a)

/-- An arbitrary plane of modes with velocity polarized in the perpendicular
coordinate. No finite-support or smallness hypothesis enters this criterion. -/
theorem parallelData_of_coordinate (a : Field) (e : Fin 3)
    (hpol : ∀ k : Frequency, ∀ j : Fin 3, j ≠ e → datumFourierCoeff a k j = 0)
    (hplane : ∀ k : Frequency, k e ≠ 0 → datumFourierCoeff a k e = 0) : ParallelData a := by
  intro p q i
  by_cases hi : i = e
  · subst i
    by_cases hq : q e = 0
    · have hdot : transportFrequencyPairing (datumFourierCoeff a) p q = 0 := by
        unfold transportFrequencyPairing
        apply Finset.sum_eq_zero
        intro j _
        by_cases hj : j = e
        · subst j
          simp [hq]
        · rw [hpol p j hj, zero_mul]
      rw [hdot, zero_mul]
    · rw [hplane q hq, mul_zero]
  · rw [hpol q i hi, mul_zero]

/-- Smooth divergence-free fields polarized in one coordinate already obey the
plane support condition, by taking Fourier coefficients of their divergence. -/
theorem parallelData_of_physical_coordinate (a : Field) (ha : SmoothSigmaZero a)
    (e : Fin 3) (hpol : ∀ (x : Vec) (j : Fin 3), j ≠ e → a x j = 0) : ParallelData a := by
  have hoff (k : Frequency) (j : Fin 3) (hj : j ≠ e) : datumFourierCoeff a k j = 0 := by
    simp [datumFourierCoeff, datumFourierIntegrand, fun x => hpol x j hj]
  apply parallelData_of_coordinate a e hoff
  intro k hk
  have hs := smoothSigmaZero_fourier_solenoidal ha k
  have hdot : (∑ j : Fin 3, (k j : ℂ) * datumFourierCoeff a k j) =
      (k e : ℂ) * datumFourierCoeff a k e := by
    apply Finset.sum_eq_single e
    · intro j _ hj
      rw [hoff k j hj, mul_zero]
    · simp
  rw [hdot] at hs
  exact (mul_eq_zero.mp hs).resolve_left (by exact_mod_cast hk)

private theorem diagonal_preserves {c : FourierCoeff} (hc : TransportOrthogonal c)
    (m : Frequency → ℂ) : TransportOrthogonal (fun k i => m k * c k i) := by
  intro p q i
  have hpair : transportFrequencyPairing (fun k j => m k * c k j) p q =
      m p * transportFrequencyPairing c p q := by
    simp only [transportFrequencyPairing, Finset.mul_sum, mul_assoc]
  change transportFrequencyPairing (fun k j => m k * c k j) p q * (m q * c q i) = 0
  rw [hpair]
  calc
    _ = (m p * m q) * (transportFrequencyPairing c p q * c q i) := by ring
    _ = 0 := by rw [hc p q i, mul_zero]

theorem parallelData_smul (r : ℝ) {a : Field} (hp : ParallelData a) :
    ParallelData (r • a) := by
  unfold ParallelData
  rw [datumFourierCoeff_real_smul]
  exact diagonal_preserves hp (fun _ => (r : ℂ))

private theorem transport_zero {c : FourierCoeff} (hc : TransportOrthogonal c)
    (N : ℕ) (k : Frequency) : coefficientTransport N c k = 0 := by
  funext i
  unfold coefficientTransport
  apply Finset.sum_eq_zero
  intro p _
  have hfactor : (∑ j : Fin 3, c p j *
      (((2 * Real.pi * ((k j - p j : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I)) =
      ((2 * Real.pi : ℝ) : ℂ) * Complex.I * transportFrequencyPairing c p (k - p) := by
    unfold transportFrequencyPairing
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.sub_apply]
    push_cast
    ring
  rw [hfactor, mul_assoc, hc p (k - p) i, mul_zero]

private theorem initial_orthogonal {ν : ℝ} {a : Field} {N : ℕ}
    (g : GalerkinSolution ν a N) (hp : ParallelData a) : TransportOrthogonal (g.coeff 0) := by
  classical
  let m := fun k : Frequency => if k ∈ cutoffModes N then (1 : ℂ) else 0
  have he : g.coeff 0 = fun k i => m k * datumFourierCoeff a k i := by
    funext k i
    rw [g.initial]
    by_cases hk : k ∈ cutoffModes N <;> simp [m, hk]
  rw [he]
  exact diagonal_preserves hp m

private def rate (ν : ℝ) (k : Frequency) : ℝ :=
  ν * (2 * Real.pi) ^ 2 * (galerkinFreqSq k : ℝ)

private theorem rate_neg (ν : ℝ) (k : Frequency) : rate ν (-k) = rate ν k := by
  simp [rate, galerkinFreqSq]

private def heatCoeff (ν : ℝ) (c : FourierCoeff) (t : ℝ) : FourierCoeff :=
  fun k i => (Real.exp (-rate ν k * t) : ℂ) * c k i

private theorem heat_deriv (ν t : ℝ) (c : FourierCoeff) (k : Frequency) (i : Fin 3) :
    HasDerivAt (fun s : ℝ => heatCoeff ν c s k i)
      (-(rate ν k : ℂ) * heatCoeff ν c t k i) t := by
  have h := (((hasDerivAt_id t).const_mul (-rate ν k)).exp.ofReal_comp).mul_const (c k i)
  refine h.congr_deriv ?_
  simp [heatCoeff, Complex.ofReal_mul] <;> ring

private def heatSolution {ν : ℝ} {a : Field} {N : ℕ} (g : GalerkinSolution ν a N)
    (hp : ParallelData a) : GalerkinSolution ν a N where
  coeff := heatCoeff ν (g.coeff 0)
  coefficient_continuous := fun k i t _ =>
    (heat_deriv ν t (g.coeff 0) k i).continuousAt.continuousWithinAt
  mode_support := by
    intro t _ k hk i
    simp [heatCoeff, g.mode_support 0 le_rfl k hk i]
  real_symmetry := by
    intro t _ k i
    change (Real.exp (-rate ν (-k) * t) : ℂ) * g.coeff 0 (-k) i =
      star ((Real.exp (-rate ν k * t) : ℂ) * g.coeff 0 k i)
    rw [rate_neg, g.real_symmetry 0 le_rfl k i, star_mul]
    have hstar : star (Real.exp (-rate ν k * t) : ℂ) =
        (Real.exp (-rate ν k * t) : ℂ) := Complex.conj_ofReal _
    rw [hstar]
    exact mul_comm _ _
  solenoidal := by
    intro t _ k
    calc
      _ = (Real.exp (-rate ν k * t) : ℂ) * ∑ i : Fin 3, (k i : ℂ) * g.coeff 0 k i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        unfold heatCoeff
        ring
      _ = 0 := by rw [g.solenoidal 0 le_rfl k, mul_zero]
  initial_integrable := g.initial_integrable
  initial := by
    intro k i
    simpa only [heatCoeff, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
      using g.initial k i
  equation := by
    intro t _ k _ i
    have horth : TransportOrthogonal (heatCoeff ν (g.coeff 0) t) :=
      diagonal_preserves (initial_orthogonal g hp) (fun p => (Real.exp (-rate ν p * t) : ℂ))
    rw [galerkinRhs, transport_zero horth N k, coefficientLeray_zero]
    simpa only [Pi.zero_apply, sub_zero, rate] using
      (heat_deriv ν t (g.coeff 0) k i).hasDerivWithinAt (s := Ici 0)

/-- The prescribed canonical projected trajectory coincides with its heat
evolution at every cutoff. The equality uses native Galerkin uniqueness. -/
theorem canonical_heat_eq (ν : ℝ) (hν : 0 < ν) (a : Field) (ha : SmoothSigmaZero a)
    (hp : ParallelData a) (N : ℕ) (t : ℝ) (ht : 0 ≤ t) (k : Frequency) (i : Fin 3) :
    (canonicalGalerkinSolution ν hν a ha N).coeff t k i =
      (Real.exp (-(ν * (2 * Real.pi) ^ 2 * (galerkinFreqSq k : ℝ)) * t) : ℂ) *
        (canonicalGalerkinSolution ν hν a ha N).coeff 0 k i := by
  let g := canonicalGalerkinSolution ν hν a ha N
  have he := canonicalGalerkinSolution_unique ν hν a ha N (heatSolution g hp) (show t ∈ Ici 0 from ht)
  exact congrFun (congrFun he k) i

theorem canonical_normSq_le (ν : ℝ) (hν : 0 < ν) (a : Field) (ha : SmoothSigmaZero a)
    (hp : ParallelData a) (N : ℕ) (t : ℝ) (ht : 0 ≤ t) (k : Frequency) (i : Fin 3) :
    Complex.normSq ((canonicalGalerkinSolution ν hν a ha N).coeff t k i) ≤
      Complex.normSq ((canonicalGalerkinSolution ν hν a ha N).coeff 0 k i) := by
  have hs : 0 ≤ galerkinFreqSq k := Finset.sum_nonneg (fun j _ => sq_nonneg (k j))
  have hs' : 0 ≤ (galerkinFreqSq k : ℝ) := by exact_mod_cast hs
  have hr : 0 ≤ rate ν k := mul_nonneg (mul_nonneg hν.le (sq_nonneg _)) hs'
  have he : Real.exp (-rate ν k * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) ht)
  rw [canonical_heat_eq ν hν a ha hp N t ht k i, Complex.normSq_mul, Complex.normSq_ofReal]
  apply mul_le_of_le_one_left (Complex.normSq_nonneg _)
  change Real.exp (-rate ν k * t) * Real.exp (-rate ν k * t) ≤ 1
  rw [← pow_two]
  exact pow_le_one₀ (Real.exp_pos _).le he

theorem canonical_dissipation_le (ν : ℝ) (hν : 0 < ν) (a : Field)
    (ha : SmoothSigmaZero a) (hp : ParallelData a) (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    coefficientDissipation N ((canonicalGalerkinSolution ν hν a ha N).coeff t) ≤
      physicalDissipation a := by
  apply le_trans (b := coefficientDissipation N ((canonicalGalerkinSolution ν hν a ha N).coeff 0))
  · unfold coefficientDissipation
    apply Finset.sum_le_sum
    intro k _
    apply Finset.sum_le_sum
    intro i _
    have hk : 0 ≤ galerkinFreqSq k := Finset.sum_nonneg (fun j _ => sq_nonneg (k j))
    exact mul_le_mul_of_nonneg_left (canonical_normSq_le ν hν a ha hp N t ht k i)
      (mul_nonneg (sq_nonneg _) (by exact_mod_cast hk))
  · exact (canonicalGalerkinSolution ν hν a ha N).coefficientDissipation_initial_le ha

/-- The same physical initial dissipation bounds every cutoff at every time,
and in particular on the datum-dependent QFB window, at the fixed viscosity. -/
theorem mem_fourierClass (ν : ℝ) (hν : 0 < ν) (a : Field) (ha : SmoothSigmaZero a)
    (hp : ParallelData a) : a ∈ NativeCoverage.fourierClass ν hν := by
  refine ⟨ha, (CoefficientCriterion.boundedOn_iff _ _ _).mpr (cofinalPeakBound_of_peakBound ?_)⟩
  refine ⟨physicalDissipation a, ?_⟩
  intro N t ht _
  rw [spectralSquare_three_eq_dissipation]
  exact canonical_dissipation_le ν hν a ha hp N t ht

/-- The complete real amplitude line of every smooth parallel datum lies in
the canonical Fourier class at the same viscosity. -/
theorem amplitude_line_subset_fourierClass (ν : ℝ) (hν : 0 < ν) (a : Field)
    (ha : SmoothSigmaZero a) (hp : ParallelData a) :
    Set.range (fun r : ℝ => r • a) ⊆ NativeCoverage.fourierClass ν hν := by
  rintro b ⟨r, rfl⟩
  exact mem_fourierClass ν hν (r • a) (Emperor.smoothSigmaZero_real_smul r ha)
    (parallelData_smul r hp)

end ModifiedNSE.ParallelCoverage
end
