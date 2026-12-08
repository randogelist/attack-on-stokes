import MasterPackage.IndependentPoissonResidueEdges_uncompiled
import MasterPackage.CanonicalGPHVRRib
import MasterPackage.FiveFormulationsV2
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.IndependentNormalizedHerglotzEdges

open IndependentPoissonResidueEdges
open SectorIdentity FiveFormulations GenuineHerglotz
open MomentBKQRRib GPTraceMomentRib CanonicalGPHVRRib

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
A canonical positive atomic Herglotz encoding of an arbitrary signed real
coordinate tower. The coordinate map is a homeomorphism onto (-1,1);
dyadic masses control all tails, without boundedness of the raw tower.
The resulting analytic transform is a NEW nonlinear encoding, not an
inhabitant of the old impossible linear Kronecker expansion.
Outside the open upper half-plane the function is extended by zero.
-/

def squash (x : ℝ) : ℝ := x / (1 + |x|)
def unsquash (u : ℝ) : ℝ := u / (1 - |u|)

theorem squash_abs_lt_one (x : ℝ) : |squash x| < 1 := by
  unfold squash
  rw [abs_div, abs_of_pos (by positivity : 0 < 1 + |x|)]
  apply (div_lt_iff₀ (by positivity : 0 < 1 + |x|)).2
  linarith

theorem unsquash_squash (x : ℝ) : unsquash (squash x) = x := by
  have hd : 0 < 1 + |x| := by positivity
  have he : 1 - |squash x| = 1 / (1 + |x|) := by
    unfold squash
    rw [abs_div, abs_of_pos hd]
    field_simp [hd.ne']
    <;> ring
  unfold unsquash
  rw [he]
  unfold squash
  field_simp [hd.ne']
  <;> ring

theorem continuous_squash : Continuous squash := by
  unfold squash
  exact continuous_id.div (continuous_const.add continuous_abs)
    (fun x => by positivity)

theorem continuousAt_unsquash_of_abs_lt_one {u : ℝ} (hu : |u| < 1) :
    ContinuousAt unsquash u := by
  unfold unsquash
  exact continuous_id.continuousAt.div
    (continuous_const.sub continuous_abs).continuousAt
    (ne_of_gt (by linarith : 0 < 1 - |u|))

theorem TENDSTO_SQUASH_IFF (a : ℕ → ℝ) (b : ℝ) :
    Tendsto (fun r => squash (a r)) atTop (𝓝 (squash b)) ↔
      Tendsto a atTop (𝓝 b) := by
  constructor
  · intro h
    have hc := (continuousAt_unsquash_of_abs_lt_one
      (squash_abs_lt_one b)).tendsto.comp h
    simpa only [Function.comp_def, unsquash_squash] using hc
  · intro h
    exact continuous_squash.continuousAt.tendsto.comp h

def dyadicWeight (n : ℕ) : ℝ := (1 / 2 : ℝ)^n
def encodedMass (n : ℕ) (x : ℝ) : ℝ :=
  dyadicWeight n * (1 + squash x)

theorem dyadicWeight_pos (n : ℕ) : 0 < dyadicWeight n := by
  unfold dyadicWeight
  positivity

theorem dyadicWeight_hasSum : HasSum dyadicWeight 2 := by
  have h := hasSum_geometric_of_norm_lt_one
    (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num [Real.norm_eq_abs])
  norm_num [dyadicWeight] at h ⊢
  exact h

theorem encodedMass_pos (n : ℕ) (x : ℝ) : 0 < encodedMass n x := by
  unfold encodedMass
  apply mul_pos (dyadicWeight_pos n)
  have h := (abs_lt.mp (squash_abs_lt_one x)).1
  linarith

theorem encodedMass_le (n : ℕ) (x : ℝ) :
    encodedMass n x ≤ 2 * dyadicWeight n := by
  unfold encodedMass
  have h := (abs_lt.mp (squash_abs_lt_one x)).2
  calc
    dyadicWeight n * (1 + squash x) ≤ dyadicWeight n * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (dyadicWeight_pos n).le
    _ = _ := by ring

theorem encodedMass_readout (n : ℕ) (x : ℝ) :
    encodedMass n x / dyadicWeight n - 1 = squash x := by
  unfold encodedMass
  field_simp [(dyadicWeight_pos n).ne']
  <;> ring

theorem ENCODED_MASS_CONVERGENCE_IFF (n : ℕ) (a : ℕ → ℝ) (b : ℝ) :
    Tendsto (fun r => encodedMass n (a r)) atTop (𝓝 (encodedMass n b)) ↔
      Tendsto a atTop (𝓝 b) := by
  constructor
  · intro h
    have h' := (h.div_const (dyadicWeight n)).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    apply (TENDSTO_SQUASH_IFF a b).mp
    simpa only [encodedMass_readout] using h'
  · intro h
    have h' := (TENDSTO_SQUASH_IFF a b).mpr h
    have h1 := (tendsto_const_nhds : Tendsto
      (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add h'
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => dyadicWeight n)
      atTop (𝓝 (dyadicWeight n))).mul h1

theorem encodedMass_sum_le_four (s : Finset ℕ) (a : ℕ → ℝ) :
    (∑ n ∈ s, encodedMass n (a n)) ≤ 4 := by
  have hSum := dyadicWeight_hasSum.mul_left (2 : ℝ)
  calc
    _ ≤ ∑ n ∈ s, 2 * dyadicWeight n :=
      Finset.sum_le_sum (fun n _ => encodedMass_le n (a n))
    _ ≤ ∑' n, 2 * dyadicWeight n :=
      hSum.summable.sum_le_tsum s
        (fun n _ => mul_nonneg (by norm_num) (dyadicWeight_pos n).le)
    _ = 4 := by rw [hSum.tsum_eq]; norm_num

def encodedTerm (a : ℕ → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (encodedMass n (a n) : ℂ) * cauchyAtom n z

def encodedSeries (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, encodedTerm a n z

def encodedProfile (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  if 0 < z.im then encodedSeries a z else 0

theorem cauchyAtom_norm_le (n : ℕ) {z : ℂ} (hz : 0 < z.im) :
    ‖cauchyAtom n z‖ ≤ z.im⁻¹ := by
  have h := Complex.abs_im_le_norm ((n : ℂ) - z)
  simp only [Complex.sub_im, Complex.natCast_im, zero_sub, abs_neg,
    abs_of_pos hz] at h
  unfold cauchyAtom
  rw [norm_inv]
  exact inv_anti₀ hz h

theorem encodedTerm_norm_le (a : ℕ → ℝ) (n : ℕ) {z : ℂ}
    (hz : 0 < z.im) : ‖encodedTerm a n z‖ ≤
      (2 * z.im⁻¹) * dyadicWeight n := by
  unfold encodedTerm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (encodedMass_pos n (a n))]
  calc
    _ ≤ (2 * dyadicWeight n) * z.im⁻¹ :=
      mul_le_mul (encodedMass_le n (a n)) (cauchyAtom_norm_le n hz)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem encodedTerm_summable (a : ℕ → ℝ) {z : ℂ} (hz : 0 < z.im) :
    Summable (fun n => encodedTerm a n z) :=
  (dyadicWeight_hasSum.summable.mul_left (2 * z.im⁻¹)).of_norm_bounded
    (fun n => encodedTerm_norm_le a n hz)

theorem encodedSeries_im_nonneg (a : ℕ → ℝ) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (encodedSeries a z).im := by
  unfold encodedSeries
  rw [← (Complex.hasSum_im (encodedTerm_summable a hz).hasSum).tsum_eq]
  apply tsum_nonneg
  intro n
  simp only [encodedTerm, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, add_zero]
  exact mul_nonneg (encodedMass_pos n (a n)).le (cauchyAtom_im_nonneg n hz)

/-- Genuine analyticity in the upper half-plane from the locally summable
Cauchy series; the raw coordinate family is completely arbitrary. -/
theorem encodedProfile_analytic (a : ℕ → ℝ) :
    AnalyticOnNhd ℂ (encodedProfile a) upperHalfPlane := by
  intro z hz
  change 0 < z.im at hz
  let δ : ℝ := z.im / 2
  let V : Set ℂ := {w | δ < w.im}
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hV : IsOpen V := isOpen_lt continuous_const Complex.continuous_im
  have hzV : z ∈ V := by change δ < z.im; dsimp [δ]; linarith
  have hdiff : DifferentiableOn ℂ (encodedSeries a) V := by
    unfold encodedSeries
    apply Complex.differentiableOn_tsum_of_summable_norm
      (u := fun n => (2 * δ⁻¹) * dyadicWeight n)
      (dyadicWeight_hasSum.summable.mul_left (2 * δ⁻¹)) _ hV
    · intro n w hw
      have hw' : δ < w.im := hw
      have hne : (n : ℂ) - w ≠ 0 := by
        intro he
        have hi := congrArg Complex.im he
        simp at hi
        linarith
      unfold encodedTerm cauchyAtom
      exact (differentiableAt_const.mul
        ((differentiableAt_const.sub differentiableAt_id).inv hne)).differentiableWithinAt
    · intro n w hw
      have hw' : δ < w.im := hw
      have hw0 : 0 < w.im := hδ.trans hw'
      have hi : w.im⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hw'.le
      exact (encodedTerm_norm_le a n hw0).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hi (by norm_num)) (dyadicWeight_pos n).le)
  have hd' : DifferentiableOn ℂ (encodedProfile a) V :=
    hdiff.congr (fun w hw => by
      have hw' : δ < w.im := hw
      simp [encodedProfile, hδ.trans hw'])
  exact hd'.analyticAt (hV.mem_nhds hzV)

theorem encodedProfile_im_nonneg (a : ℕ → ℝ) (z : ℂ)
    (hz : z ∈ upperHalfPlane) : 0 ≤ (encodedProfile a z).im := by
  change 0 < z.im at hz
  simpa [encodedProfile, hz] using encodedSeries_im_nonneg a hz

/-- Coordinatewise convergence gives convergence of every complex probe by
a single dyadic dominating series. No uniform bound on the raw tower. -/
theorem COORDINATES_TO_ENCODED_PROFILE
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (h : ∀ n, Tendsto (fun r => a r n) atTop (𝓝 (b n))) :
    ∀ z : ℂ, Tendsto (fun r => encodedProfile (a r) z) atTop
      (𝓝 (encodedProfile b z)) := by
  intro z
  by_cases hz : 0 < z.im
  · simp only [encodedProfile, if_pos hz, encodedSeries]
    apply tendsto_tsum_of_dominated_convergence
      (bound := fun n => (2 * z.im⁻¹) * dyadicWeight n)
      (dyadicWeight_hasSum.summable.mul_left (2 * z.im⁻¹))
    · intro n
      have hm := (ENCODED_MASS_CONVERGENCE_IFF n (fun r => a r n) (b n)).mpr (h n)
      have hc := (Complex.continuous_ofReal.tendsto (encodedMass n (b n))).comp hm
      simpa only [encodedTerm, Function.comp_def] using hc.mul tendsto_const_nhds
    · exact Eventually.of_forall (fun r n => encodedTerm_norm_le (a r) n hz)
  · simpa only [encodedProfile, if_neg hz] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))

def encodedPoissonProbe (a : ℕ → ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  ∑' n : ℕ, encodedMass n (a n) * poissonKernel m n y

theorem poissonKernel_le_one (m n : ℕ) {y : ℝ} (hy : 0 < y) :
    poissonKernel m n y ≤ 1 := by
  unfold poissonKernel
  have hd : 0 < ((n : ℝ) - (m : ℝ))^2 + y^2 := by positivity
  apply (div_le_iff₀ hd).mpr
  linarith [sq_nonneg ((n : ℝ) - (m : ℝ))]

theorem encodedPoisson_summable (a : ℕ → ℝ) (m : ℕ) {y : ℝ}
    (hy : 0 < y) : Summable (fun n => encodedMass n (a n) * poissonKernel m n y) := by
  apply (dyadicWeight_hasSum.summable.mul_left (2 : ℝ)).of_nonneg_of_le
  · intro n
    exact mul_nonneg (encodedMass_pos n (a n)).le (poissonKernel_nonneg m n y)
  · intro n
    calc
      _ ≤ encodedMass n (a n) * 1 := mul_le_mul_of_nonneg_left
        (poissonKernel_le_one m n hy) (encodedMass_pos n (a n)).le
      _ ≤ _ := by rw [mul_one]; exact encodedMass_le n (a n)

theorem ENCODED_POISSON_INTERIOR_READOUT (a : ℕ → ℝ) (m : ℕ) {y : ℝ}
    (hy : 0 < y) :
    y * (encodedProfile a (Complex.mk (m : ℝ) y)).im =
      encodedPoissonProbe a m y := by
  have hz : 0 < (Complex.mk (m : ℝ) y).im := hy
  simp only [encodedProfile, if_pos hz, encodedSeries, encodedPoissonProbe]
  rw [← (Complex.hasSum_im (encodedTerm_summable a hz).hasSum).tsum_eq,
    ← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [encodedTerm, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, add_zero]
  rw [← cauchyAtom_poisson_readout m n y]
  ring

/-- Infinite residue estimate, obtained by passing the finite estimate to
the summable limit. A single bound 4 controls all encoded towers. -/
theorem ENCODED_POISSON_RESIDUE_LEAKAGE
    (a : ℕ → ℝ) (m : ℕ) {y : ℝ} (hy : 0 < y) :
    0 ≤ encodedPoissonProbe a m y - encodedMass m (a m) ∧
      encodedPoissonProbe a m y - encodedMass m (a m) ≤ y^2 * 4 := by
  have hs : Tendsto (fun N : ℕ => poissonProbe (Finset.range N)
      (fun n => encodedMass n (a n)) m y) atTop
        (𝓝 (encodedPoissonProbe a m y)) :=
    (encodedPoisson_summable a m hy).hasSum.tendsto_sum_nat
  have ht := hs.sub (tendsto_const_nhds : Tendsto
    (fun _ : ℕ => encodedMass m (a m)) atTop (𝓝 (encodedMass m (a m))))
  have hb : ∀ᶠ N : ℕ in atTop,
      0 ≤ poissonProbe (Finset.range N) (fun n => encodedMass n (a n)) m y -
          encodedMass m (a m) ∧
        poissonProbe (Finset.range N) (fun n => encodedMass n (a n)) m y -
          encodedMass m (a m) ≤ y^2 * 4 := by
    filter_upwards [eventually_ge_atTop (m + 1)] with N hN
    exact FINITE_POISSON_RESIDUE_LEAKAGE (Finset.range N)
      (fun n => encodedMass n (a n)) (fun n => (encodedMass_pos n (a n)).le)
      m (Finset.mem_range.mpr (by omega)) (encodedMass_sum_le_four _ a) hy
  exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds ht (hb.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto ht tendsto_const_nhds (hb.mono fun _ h => h.2)⟩

theorem ENCODED_PROFILE_TO_COORDINATES
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (h : ∀ z : ℂ, 0 < z.im →
      Tendsto (fun r => encodedProfile (a r) z) atTop (𝓝 (encodedProfile b z))) :
    ∀ m, Tendsto (fun r => a r m) atTop (𝓝 (b m)) := by
  intro m
  apply (ENCODED_MASS_CONVERGENCE_IFF m (fun r => a r m) (b m)).mp
  apply COORDINATE_CONVERGENCE_OF_INTERIOR_PROBES
    (fun r => encodedMass m (a r m)) (encodedMass m (b m))
    (fun r y => encodedPoissonProbe (a r) m y)
    (fun y => encodedPoissonProbe b m y)
  · intro ε hε
    let y : ℝ := min 1 (ε / 8)
    have hy : 0 < y := lt_min zero_lt_one (by linarith)
    have hy1 : y ≤ 1 := min_le_left _ _
    have hy2 : y ≤ ε / 8 := min_le_right _ _
    have hsq : y^2 ≤ y := by
      nlinarith [mul_nonneg hy.le (sub_nonneg.mpr hy1)]
    have hsmall : y^2 * 4 < ε := by linarith
    refine ⟨y, hy, ?_, ?_⟩
    · intro r
      obtain ⟨h0, hu⟩ := ENCODED_POISSON_RESIDUE_LEAKAGE (a r) m hy
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg h0]
      exact hu.trans_lt hsmall
    · obtain ⟨h0, hu⟩ := ENCODED_POISSON_RESIDUE_LEAKAGE b m hy
      rw [Real.dist_eq, abs_of_nonneg h0]
      exact hu.trans_lt hsmall
  · intro y hy
    have hi := (Complex.continuous_im.tendsto
      (encodedProfile b (Complex.mk (m : ℝ) y))).comp
      (h (Complex.mk (m : ℝ) y) hy)
    have hc : Tendsto (fun _ : ℕ => y) atTop (𝓝 y) := tendsto_const_nhds
    simpa only [Function.comp_def, ENCODED_POISSON_INTERIOR_READOUT _ m hy] using hc.mul hi

/-- Canonical genuine Herglotz data for every raw tower, without a provider
asserting its existence or an arbitrary linear interpolation. -/
def normalizedHerglotzData (M : HausdorffMomentData) : GenuineHerglotzData where
  profile := fun s r => encodedProfile (M.moment s r)
  targetProfile := fun s => encodedProfile (M.targetMoment s)
  profile_analytic := fun s r => encodedProfile_analytic (M.moment s r)
  profile_im_nonneg := fun s r => encodedProfile_im_nonneg (M.moment s r)
  target_analytic := fun s => encodedProfile_analytic (M.targetMoment s)
  target_im_nonneg := fun s => encodedProfile_im_nonneg (M.targetMoment s)

theorem RAW_MOMENT_IFF_NORMALIZED_HERGLOTZ
    (M : HausdorffMomentData) (s : MasterSector) :
    HVRMomentAt M s ↔ GenuineHerglotzAt (normalizedHerglotzData M) s := by
  constructor
  · intro h
    exact COORDINATES_TO_ENCODED_PROFILE (M.moment s) (M.targetMoment s) h
  · intro h
    exact ENCODED_PROFILE_TO_COORDINATES (M.moment s) (M.targetMoment s)
      (fun z _ => h z)

theorem CANONICAL_GP_IFF_NORMALIZED_HERGLOTZ
    (M : HausdorffMomentData) (s : MasterSector) :
    GPTraceMomentAt (gpTraceDataOfHausdorff M) s ↔
      GenuineHerglotzAt (normalizedHerglotzData M) s :=
  (CANONICAL_GP_TRACE_MOMENT_AT_IFF_HVR_MOMENT_AT M s).trans
    (RAW_MOMENT_IFF_NORMALIZED_HERGLOTZ M s)

theorem DERIVED_BKQR_IFF_NORMALIZED_HERGLOTZ
    (M : HausdorffMomentData) (s : MasterSector) :
    BKQRAt (derivedBKQRData M) s ↔ GenuineHerglotzAt (normalizedHerglotzData M) s :=
  (FiveFormulationsV2.HVR_MOMENT_AT_IFF_DERIVED_BKQR_AT M s).symm.trans
    (RAW_MOMENT_IFF_NORMALIZED_HERGLOTZ M s)

#print axioms TENDSTO_SQUASH_IFF
#print axioms ENCODED_MASS_CONVERGENCE_IFF
#print axioms encodedProfile_analytic
#print axioms ENCODED_POISSON_RESIDUE_LEAKAGE
#print axioms ENCODED_PROFILE_TO_COORDINATES
#print axioms CANONICAL_GP_IFF_NORMALIZED_HERGLOTZ
#print axioms DERIVED_BKQR_IFF_NORMALIZED_HERGLOTZ

end MasterPackage.IndependentNormalizedHerglotzEdges
