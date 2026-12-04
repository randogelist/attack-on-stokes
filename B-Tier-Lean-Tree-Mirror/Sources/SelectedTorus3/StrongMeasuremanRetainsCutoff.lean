import StrongMeasuremanFixedLaw
import StrongMeasuremanGaussianMarginals
import SingularClosure.PeriodicFourierRealization
import SingularClosure.SmoothFourierLaplacian

/-! The retained real standard-normal coordinates determine each native spherical
Galerkin coefficient of the original sampled field. -/

namespace StrongMeasureman.TorusGaussian

open Set Filter MeasureTheory ProbabilityTheory ModifiedNSE SingularClosure TorusModes
open MethbokeAddon.EhrenfestObstruction AttackOnStokes.XRegular
open scoped ENNReal Topology

set_option autoImplicit false

noncomputable section

/-- A component of the physical complex Fourier coefficient of the periodic lift. -/
private def physicalCoeff (k : SingularClosure.Frequency) (i : Fin 3) :
    Measureman.periodicSmoothData 3 →L[ℝ] ℂ where
  toFun z := datumFourierCoeff (periodicCodeDatum z).val k i
  map_add' a b := by
    change datumFourierCoeff ((periodicCodeDatum a).val + (periodicCodeDatum b).val) k i = _
    rw [datumFourierCoeff_add _ _ (periodicCodeDatum a).property.1.continuous
      (periodicCodeDatum b).property.1.continuous]
    rfl
  map_smul' c a := by
    change datumFourierCoeff (c • (periodicCodeDatum a).val) k i = c • _
    rw [datumFourierCoeff_real_smul]
    rfl
  cont := continuous_datumFourierCoeff periodicCodeDatum continuous_periodicCodeDatum_joint k i

/-- Keep the two polarizations and both real phases of every positive frequency
in the native spherical cutoff. -/
def retainedInputs (n : ℕ) : Finset Index := by
  classical
  exact ((cutoffModes (n + 1)).subtype Positive).product Finset.univ

@[simp] theorem mem_retainedInputs {n : ℕ} (j : Index) :
    j ∈ retainedInputs n ↔ j.1.val ∈ cutoffModes (n + 1) := by
  classical
  simp [retainedInputs]

/-- The fundamental-cube coefficient of the lift equals the physical torus coefficient. -/
theorem nativeCoeff_eq_physicalCoeff (z : Measureman.periodicSmoothData 3)
    (k : TorusGaussian.Frequency) (i : Fin 3) :
    datumFourierCoeff (periodicCodeDatum z).val k i = Physical.coeff z.val.1 k i := by
  rw [← torusDatumComponent_fourierCoeff]
  have hrep (θ : Periodic.Torus 3) :
      Periodic.quotientPoint (torusDatumRepresentative θ) = θ :=
    funext (torusDatumRepresentative_coe θ)
  change UnitAddTorus.mFourierCoeff
    (fun θ => ((z.val.1 (Periodic.quotientPoint (torusDatumRepresentative θ)) i : ℝ) : ℂ)) k = _
  simp_rw [hrep]
  rfl

private theorem trig_complex_linear (l : TorusGaussian.Frequency) (s : Bool) :
    ∃ a b : ℂ, ∀ x : Periodic.Torus 3,
      (trig l s x : ℂ) = a * UnitAddTorus.mFourier l x + b * UnitAddTorus.mFourier (-l) x := by
  cases s
  · refine ⟨1 / 2, 1 / 2, fun x => ?_⟩
    change ((UnitAddTorus.mFourier l x).re : ℂ) = _
    rw [Complex.re_eq_add_conj, UnitAddTorus.mFourier_neg]
    ring
  · refine ⟨1 / (2 * Complex.I), -(1 / (2 * Complex.I)), fun x => ?_⟩
    change ((UnitAddTorus.mFourier l x).im : ℂ) = _
    rw [Complex.im_eq_sub_conj, UnitAddTorus.mFourier_neg]
    ring

/-- A polarized real wave has complex Fourier support at its two signed frequencies. -/
theorem physicalCoeff_wave_zero {k l : TorusGaussian.Frequency}
    (hk : k ≠ l) (hn : k ≠ -l) (p : Fin 2) (s : Bool) (i : Fin 3) :
    Physical.coeff (wave l p s) k i = 0 := by
  obtain ⟨a, b, hab⟩ := trig_complex_linear l s
  let c : ℂ := ((Real.sqrt 2 * polarization l p i : ℝ) : ℂ)
  have heq : (fun x : Periodic.Torus 3 =>
      UnitAddTorus.mFourier (-k) x • (((wave l p s x) i : ℝ) : ℂ)) =
      fun x => (c * a) * UnitAddTorus.mFourier (-k + l) x +
        (c * b) * UnitAddTorus.mFourier (-k + -l) x := by
    funext x
    simp only [wave, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      hab, UnitAddTorus.mFourier_add, c]
    ring
  have int (v : ℂ) (m : TorusGaussian.Frequency) :
      Integrable (fun x : Periodic.Torus 3 => v * UnitAddTorus.mFourier m x) :=
    (continuous_const.mul (UnitAddTorus.mFourier m).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₁ : -k + l ≠ 0 := by
    rwa [add_comm, ← sub_eq_add_neg, sub_ne_zero, ne_comm]
  have h₂ : -k + -l ≠ 0 := by
    rwa [add_comm, ← sub_eq_add_neg, sub_ne_zero, ne_comm]
  have hc : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa only [ENNReal.ofReal_one, one_smul] using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  have hv : (volume : Measure (Periodic.Torus 3)) = Measure.pi
      (fun _ : Fin 3 => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
    change Measure.pi (fun _ : Fin 3 => (volume : Measure UnitAddCircle)) = _
    rw [hc]
  change (∫ x, UnitAddTorus.mFourier (-k) x • (((wave l p s x) i : ℝ) : ℂ)
      ∂Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle)) = _
  rw [← hv]
  rw [heq, integral_add (int _ _) (int _ _), integral_const_mul, integral_const_mul,
    integral_character, integral_character, if_neg h₁, if_neg h₂]
  ring

/-- An omitted real coordinate makes zero contribution at every retained complex frequency. -/
theorem nativeCoeff_atom_eq_zero {n : ℕ} {j : Index} (hj : j ∉ retainedInputs n)
    {k : TorusGaussian.Frequency} (hk : k ∈ cutoffModes (n + 1)) (i : Fin 3) :
    datumFourierCoeff (periodicCodeDatum (gaussianMode j)).val k i = 0 := by
  rw [nativeCoeff_eq_physicalCoeff]
  have hnot := mt (mem_retainedInputs j).mpr hj
  have hp : k ≠ j.1.val := fun h => hnot (h ▸ hk)
  have hm : k ≠ -j.1.val := by
    intro he
    have hneg := cutoffModes_neg_mem hk
    exact hnot (by simpa [he] using hneg)
  change Physical.coeff (codedWave j.1.val (freq_ne_zero _) j.2.1 j.2.2).val.1 k i = _
  rw [codedWave_field]
  exact physicalCoeff_wave_zero hp hm _ _ _

/-- Zero extension retains precisely the selected atoms, pointwise on the
entire finite coordinate space. -/
theorem synthesis_zeroExtend (J : Finset Index) (x : J → ℝ) :
    synthesis (GaussianMarginals.zeroExtend J x) =
      ∑ j : J, (sigma j.val.1.val * x j) • gaussianMode j.val := by
  classical
  unfold synthesis periodicSeries
  rw [tsum_eq_sum (s := J)]
  · rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro j _
    simp [coefficient, GaussianMarginals.zeroExtend, j.property]
  · intro j hj
    simp [coefficient, GaussianMarginals.zeroExtend, hj]

/-- The finite sample gives a weighted sum of the actual complex Fourier
coefficients of the polarized physical modes, component by component. -/
theorem nativeCoeff_zeroExtend (J : Finset Index) (x : J → ℝ)
    (k : TorusGaussian.Frequency) (i : Fin 3) :
    datumFourierCoeff (datum (GaussianMarginals.zeroExtend J x)).val k i =
      ∑ j : J, (sigma j.val.1.val * x j) • Physical.coeff (gaussianMode j.val).val.1 k i := by
  change physicalCoeff k i (synthesis (GaussianMarginals.zeroExtend J x)) = _
  rw [synthesis_zeroExtend, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  exact congrArg ((sigma j.val.1.val * x j) • ·)
    (nativeCoeff_eq_physicalCoeff (gaussianMode j.val) k i)

/-- Finite support gives convergence at every zero-extended input. -/
theorem hasSum_synthesis_zeroExtend (J : Finset Index) (x : J → ℝ) :
    HasSum (fun j => coefficient j (GaussianMarginals.zeroExtend J x) • gaussianMode j)
      (synthesis (GaussianMarginals.zeroExtend J x)) := by
  apply Summable.hasSum
  apply summable_of_ne_finset_zero (s := J)
  intro j hj
  simp [coefficient, GaussianMarginals.zeroExtend, hj]

/-- Restricting the original real sample to the spherical inputs preserves its
whole native complex Galerkin state on one full-measure set for each cutoff. -/
theorem retainsCutoff : GaussianMarginals.RetainsCutoff datum retainedInputs := by
  classical
  intro n
  filter_upwards [ae_hasSum_synthesis] with ω hω
  intro k hk
  funext i
  let L := physicalCoeff k i
  let v := GaussianMarginals.zeroExtend (retainedInputs n) ((retainedInputs n).restrict ω)
  have heq : (fun j => L (coefficient j ω • gaussianMode j)) =
      (fun j => L (coefficient j v • gaussianMode j)) := by
    funext j
    rw [map_smul, map_smul]
    by_cases hj : j ∈ retainedInputs n
    · simp [coefficient, v, GaussianMarginals.zeroExtend, hj, Finset.restrict]
    · have hz : L (gaussianMode j) = 0 := nativeCoeff_atom_eq_zero hj hk i
      simp [hz]
  have hfull := hω.mapL L
  have hfin := (hasSum_synthesis_zeroExtend (retainedInputs n)
    ((retainedInputs n).restrict ω)).mapL L
  rw [heq] at hfull
  exact hfull.unique hfin

private theorem measurable_datum_eval (x : Vec) : Measurable (fun ω => (datum ω).val x) :=
  measurable_sample_periodicCodeDatum_eval synthesis measurable_synthesis x

/-- The joint complex Fourier state on the spherical cutoff has the finite
Gaussian law evaluated on the genuine zero-extended original datum. -/
theorem joint_nativeCutoffLaw_eq_finiteGaussian (n : ℕ) :
    standardLaw.map (fun s (k : ↥(cutoffModes (n + 1))) (i : Fin 3) =>
      datumFourierCoeff (datum s).val k.val i) =
    (Measure.pi (fun _ : retainedInputs n => gaussianReal 0 1)).map
      (fun x (k : ↥(cutoffModes (n + 1))) (i : Fin 3) =>
        datumFourierCoeff (datum (GaussianMarginals.zeroExtend (retainedInputs n) x)).val k.val i) := by
  let F := fun s (k : ↥(cutoffModes (n + 1))) (i : Fin 3) =>
    datumFourierCoeff (datum s).val k.val i
  have hF : Measurable F := measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun i =>
    measurable_datumFourierCoeff datum measurable_datum_eval k.val i
  let R := (retainedInputs n).restrict (π := fun _ : Index => ℝ)
  let Z := GaussianMarginals.zeroExtend (retainedInputs n)
  have heq : F =ᵐ[standardLaw] (F ∘ Z) ∘ R := by
    filter_upwards [retainsCutoff n] with s hs
    funext k i
    exact congrFun (hs k.val k.property) i
  calc
    standardLaw.map F = standardLaw.map ((F ∘ Z) ∘ R) := Measure.map_congr heq
    _ = (standardLaw.map R).map (F ∘ Z) := (Measure.map_map
      (hF.comp (GaussianMarginals.measurable_zeroExtend (retainedInputs n))) (measurable_restrict _)).symm
    _ = _ := by simp only [standardLaw, R, Measure.infinitePi_map_restrict, F, Z, Function.comp_def]

/-- At each cutoff and threshold, the projected-horizon tail probability equals
the finite Gaussian product probability computed on the same retained atoms. -/
theorem prefixTail_eq_finiteGaussian (ν : ℝ) (hν : 0 < ν) (n M : ℕ) :
    cutoffTailMass standardLaw (fun j => prefixBudgetAction ν hν j ∘ datum) M n =
      GaussianMarginals.marginalTail ν hν datum (retainedInputs n) n M :=
  GaussianMarginals.prefixTail_eq_finiteGaussian ν hν datum retainedInputs
    measurable_datum_eval retainsCutoff n M

/-- Tightness along a subsequence for the original QFB actions is equivalent
to arbitrarily late small tails for the concrete finite Gaussian marginals. -/
theorem tight_iff_finiteGaussian (ν : ℝ) (hν : 0 < ν) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ tightAlong standardLaw (fun n => torusBudgetAction ν hν n ∘ datum) φ) ↔
      ∀ ε : ℝ, 0 < ε → ∃ M, ∃ᶠ n in atTop,
        GaussianMarginals.marginalTail ν hν datum (retainedInputs n) n M < ε :=
  GaussianMarginals.tight_iff_finiteGaussian ν hν datum retainedInputs
    measurable_datum_eval retainsCutoff

/-- Almost sure ordinary regularity for this fixed datum law has the same
concrete finite Gaussian tail criterion. -/
theorem regular_ae_iff_finiteGaussian (ν : ℝ) (hν : 0 < ν) :
    (∀ᵐ ω ∂standardLaw, Regular3 ν (datum ω).val) ↔
      ∀ ε : ℝ, 0 < ε → ∃ M, ∃ᶠ n in atTop,
        GaussianMarginals.marginalTail ν hν datum (retainedInputs n) n M < ε := by
  rw [regular_ae_iff_frequently_small_prefix ν hν]
  simp only [prefixTail_eq_finiteGaussian ν hν]

local instance : MeasurableSpace (Measureman.periodicSmoothData 3) := borel _
local instance : BorelSpace (Measureman.periodicSmoothData 3) := ⟨rfl⟩

/-- The same finite Gaussian probability computes the projected-horizon tail
on the pushforward law of the actual smooth field. -/
theorem fieldLaw_prefixTail_eq_finiteGaussian (ν : ℝ) (hν : 0 < ν) (n M : ℕ) :
    cutoffTailMass fieldLaw (fun j => prefixBudgetAction ν hν j ∘ periodicCodeDatum) M n =
      GaussianMarginals.marginalTail ν hν datum (retainedInputs n) n M := by
  calc
    _ = cutoffTailMass standardLaw (fun j => prefixBudgetAction ν hν j ∘ datum) M n := by
      unfold cutoffTailMass Measure.real fieldLaw
      rw [Measure.map_apply measurable_synthesis
        (measurableSet_lt measurable_const (measurable_prefixBudgetAction ν hν periodicCodeDatum
          measurable_periodicCodeDatum_eval n))]
      rfl
    _ = _ := prefixTail_eq_finiteGaussian ν hν n M

#print axioms nativeCoeff_zeroExtend
#print axioms joint_nativeCutoffLaw_eq_finiteGaussian
#print axioms fieldLaw_prefixTail_eq_finiteGaussian
#print axioms retainsCutoff
#print axioms prefixTail_eq_finiteGaussian
#print axioms tight_iff_finiteGaussian
#print axioms regular_ae_iff_finiteGaussian

end
end StrongMeasureman.TorusGaussian
