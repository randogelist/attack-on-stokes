import PreLean.Spine.Admission.PAHVRSampling

/-!
# Truncating the arithmetic side of AHVR sampling

For each fixed choice of even shifts the finite prime-power sums converge
entrywise. A finite sum of absolute errors in each row controls all vectors
simultaneously, including when the coordinate set is empty.
-/

noncomputable section

namespace Secondgen.Admission

open Filter
open scoped Topology

variable {I : Finset Index}

def ahvrCutoffSamples (q : I → ℕ) (N : ℕ) (p : Poly) (r : I) : ℂ :=
  ∑ n ∈ Finset.range N, mangoldtBeta I p n * (point n : ℂ) ^ (q r)

private def cutoffEntry (s N : ℕ) (i : Index) : ℂ :=
  ∑ n ∈ Finset.range N, mangoldtBeta {i} (MvPolynomial.X i) n * (point n : ℂ) ^ s

def ahvrCutoffMap (q : I → ℕ) (N : ℕ) : (I → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun v r := ∑ i : I, v i * cutoffEntry (q r) N i
  map_add' v w := by
    funext r
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a v := by
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

theorem ahvrCutoffSamples_eq (q : I → ℕ) (N : ℕ) (p : Poly) :
    ahvrCutoffSamples q N p = ahvrCutoffMap q N (ahvrGradient I p) := by
  funext r
  change _ = ∑ i ∈ I.attach, gradient p i * cutoffEntry (q r) N i
  rw [I.sum_attach (fun i => gradient p i * cutoffEntry (q r) N i)]
  simp only [ahvrCutoffSamples, cutoffEntry, mangoldtBeta, beta, Finset.sum_singleton,
    gradient, MvPolynomial.pderiv_X_self, map_one, one_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
  ac_rfl

private def fullEntry (s : ℕ) (i : Index) : ℂ :=
  ahvrCorrectionJet (ahvrSampleShift s) i - ahvrSpectralJet (ahvrSampleShift s) i

private theorem cutoffEntry_limit (s : ℕ) (i : Index) :
    Tendsto (fun N => cutoffEntry s N i) atTop (𝓝 (fullEntry s i)) := by
  have hs := ahvrSampleShift_nonneg s
  have he : -2 < (ahvrSampleShift s : ℂ).re := by rw [Complex.ofReal_re]; linarith
  rw [fullEntry, ahvrSpectralJet_eq_germ _ hs, ahvr_germ_jet_eq _ he,
    sub_sub_cancel, ahvrSampleShift, Complex.ofReal_natCast]
  simpa only [cutoffEntry, PFunctional, Finset.sum_singleton, gradient,
    MvPolynomial.pderiv_X_self, map_one, one_mul, ahvrEven] using
    (ahvr_even_hasSum {i} (MvPolynomial.X i) s).tendsto_sum_nat

private def rowError (q : I → ℕ) (N : ℕ) (r : I) : ℝ :=
  ∑ i : I, ‖cutoffEntry (q r) N i - fullEntry (q r) i‖

private theorem rowError_limit (q : I → ℕ) (r : I) :
    Tendsto (fun N => rowError q N r) atTop (𝓝 0) := by
  have h : Tendsto (fun N => rowError q N r) atTop (𝓝 (∑ _ : I, (0 : ℝ))) := by
    unfold rowError
    refine tendsto_finsetSum _ ?_
    intro i _
    simpa only [sub_self, norm_zero] using
      ((cutoffEntry_limit (q r) i).sub_const (fullEntry (q r) i)).norm
  simpa only [Finset.sum_const_zero] using h

private theorem cutoff_row_error (q : I → ℕ) (N : ℕ) (v : I → ℂ) (r : I) :
    ‖(ahvrCutoffMap q N v - ahvrFullMap q v) r‖ ≤ rowError q N r * ‖v‖ := by
  change ‖(∑ i : I, v i * cutoffEntry (q r) N i) -
      ∑ i : I, v i * fullEntry (q r) i‖ ≤ _
  rw [← Finset.sum_sub_distrib, rowError, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [← mul_sub, norm_mul, mul_comm ‖v i‖]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (norm_nonneg _)

/-- One sufficiently large arithmetic cutoff works uniformly for every vector. -/
theorem ahvrCutoff_close (q : I → ℕ) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ N : ℕ in atTop, ∀ v, K * ‖ahvrCutoffMap q N v - ahvrFullMap q v‖ ≤
      (1 / 2 : ℝ) * ‖v‖ := by
  have he : ∀ᶠ N : ℕ in atTop, ∀ r : I, rowError q N r < 1 / 2 / K :=
    eventually_all.mpr fun r => (rowError_limit q r).eventually (gt_mem_nhds (by positivity))
  filter_upwards [he] with N hN v
  rw [mul_comm K, ← le_div_iff₀ hK, ← div_mul_eq_mul_div]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1 / 2 / K * ‖v‖)).mpr
  intro r
  exact (cutoff_row_error q N v r).trans (mul_le_mul_of_nonneg_right (hN r).le (norm_nonneg _))

end Secondgen.Admission
