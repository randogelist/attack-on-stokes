import StrongMeasuremanTorus

/-! # The QFB horizon of a spherical Fourier projection

The difference in action between the full and projected waiting times is
controlled by the energy in the omitted Fourier modes. Both actions use the
same native Galerkin trajectory.
-/

set_option autoImplicit false
open Set Filter MeasureTheory SingularClosure
open MethbokeAddon.EhrenfestObstruction AttackOnStokes.XRegular
open scoped ENNReal

namespace StrongMeasureman
noncomputable section

/-- Kinetic energy in the nonzero spherical modes of radius at most `n + 1`. -/
def prefixEnergy (a : SmoothDatum) (n : ℕ) : ℝ :=
  coefficientEnergy (n + 1) (datumFourierCoeff a.val)

/-- Largest Laplacian eigenvalue on the spherical cutoff. -/
def cutoffEigenvalue (n : ℕ) : ℝ := (2 * Real.pi) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2

/-- QFB waiting time computed from the same modes as the Galerkin flow. -/
def prefixWindow (ν : ℝ) (a : SmoothDatum) (n : ℕ) : ℝ :=
  prefixEnergy a n ^ 2 / (8 * Real.pi ^ 2 * ν ^ 5)

theorem prefixWindow_le (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ) :
    prefixWindow ν a n ≤ torusQFBWindow ν a := by
  rw [torusQFBWindow_eq, prefixWindow]
  have h := coefficientEnergy_initial_cutoff_le (n + 1) a.val a.property.smooth.continuous
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (coefficientEnergy_nonneg _ _) h 2) (by positivity)

/-- Pointwise Bernstein bound from spherical support and Galerkin energy decay. -/
theorem canonicalD_le_prefixEnergy (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    canonicalD ν hν a n t ≤ cutoffEigenvalue n * prefixEnergy a n := by
  let g := canonicalFamily ν hν a n
  have he := g.coefficientEnergy_le_initial hν.le ht
  rw [g.coefficientEnergy_initial_eq] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he
    (show 0 ≤ cutoffEigenvalue n by unfold cutoffEigenvalue; positivity))
  change coefficientDissipation (n + 1) (g.coeff t) ≤
    cutoffEigenvalue n * coefficientEnergy (n + 1) (g.coeff t)
  unfold coefficientDissipation coefficientEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hk' := ((mem_cutoffModes_iff (n+1) k).mp hk).2.2
  have hkr : (galerkinFreqSq k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hk'
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkr (sq_nonneg _))
    (Complex.normSq_nonneg _)

/-- Quantitative comparison of the two actions for the actual spherical cutoff. -/
theorem torusBudgetAction_le_prefix_add (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ) :
    torusBudgetAction ν hν n a ≤ action (torusDensity ν hν a) (prefixWindow ν a n) n +
      ENNReal.ofReal ((cutoffEigenvalue n * prefixEnergy a n) ^ 2 / ν ^ 3) *
        ENNReal.ofReal (torusQFBWindow ν a - prefixWindow ν a n) := by
  let H := torusQFBWindow ν a
  let h := prefixWindow ν a n
  let C := (cutoffEigenvalue n * prefixEnergy a n) ^ 2 / ν ^ 3
  have hh : 0 ≤ h := by dsimp [h, prefixWindow]; positivity
  have hcover : Icc (0 : ℝ) H ⊆ Icc 0 h ∪ Ioc h H := by
    intro t ht
    rcases le_or_gt t h with he | he
    · exact Or.inl ⟨ht.1, he⟩
    · exact Or.inr ⟨he, ht.2⟩
  have hpart : (∫⁻ t in Ioc h H, torusDensity ν hν a n t) ≤
      ENNReal.ofReal C * ENNReal.ofReal (H - h) := by
    calc
      _ ≤ ∫⁻ _ in Ioc h H, ENNReal.ofReal C := by
        apply setLIntegral_mono measurable_const
        intro t ht
        apply ENNReal.ofReal_le_ofReal
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (canonicalD_nonneg ν hν a n t)
            (canonicalD_le_prefixEnergy ν hν a n (hh.trans ht.1.le)) 2) (by positivity)
      _ = _ := by rw [setLIntegral_const, Real.volume_Ioc]
  exact ((lintegral_mono_set hcover).trans (lintegral_union_le _ _ _)).trans
    (add_le_add le_rfl hpart)

/-- A bound in terms of just the initial kinetic energy and the omitted energy. -/
theorem torusBudgetAction_le_prefix_add_tail (ν : ℝ) (hν : 0 < ν)
    (a : SmoothDatum) (n : ℕ) :
    torusBudgetAction ν hν n a ≤ action (torusDensity ν hν a) (prefixWindow ν a n) n +
      ENNReal.ofReal (cutoffEigenvalue n ^ 2 * physicalEnergy a.val ^ 3 *
        (physicalEnergy a.val - prefixEnergy a n) / (4 * Real.pi ^ 2 * ν ^ 8)) := by
  apply (torusBudgetAction_le_prefix_add ν hν a n).trans
  apply add_le_add le_rfl
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [torusQFBWindow_eq, prefixWindow]
  let E := physicalEnergy a.val
  let e := prefixEnergy a n
  let L := cutoffEigenvalue n
  have he : 0 ≤ e := coefficientEnergy_nonneg _ _
  have heE : e ≤ E := coefficientEnergy_initial_cutoff_le _ _ a.property.smooth.continuous
  have hE := he.trans heE
  change (L * e) ^ 2 / ν ^ 3 * (E ^ 2 / _ - e ^ 2 / _) ≤ _
  calc
    _ = L ^ 2 * (e ^ 2 * (E + e)) * (E - e) / (8 * Real.pi ^ 2 * ν ^ 8) := by
      field_simp [Real.pi_ne_zero, hν.ne']; ring
    _ ≤ L ^ 2 * (E ^ 2 * (E + E)) * (E - e) / (8 * Real.pi ^ 2 * ν ^ 8) := by
      gcongr
    _ = _ := by
      change _ = L ^ 2 * E ^ 3 * (E - e) / _
      ring

private def modeEnergy (a : SmoothDatum) (ki : FourierIndex) : ℝ :=
  Complex.normSq (datumFourierCoeff a.val ki.1 ki.2)

private theorem modeEnergy_summable (a : SmoothDatum) : Summable (modeEnergy a) := by
  have hs := (SMOOTH_DATUM_MEM_TORUS_SOBOLEV 0 a.val a.property.smooth
    a.property.periodic).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  change Summable (fun ki : FourierIndex => Complex.normSq (datumFourierCoeff a.val ki.1 ki.2))
  simpa [modeEnergy, sobolevWeightedCoeff, Real.rpow_two, Complex.normSq_eq_norm_sq] using hs

private theorem modeEnergy_sum (a : SmoothDatum) : physicalEnergy a.val = ∑' ki, modeEnergy a ki := by
  let c := datumFourierCoeff a.val
  have hr := ALL_SOBOLEV_IMP_RAPID_SCALAR c
    (fun s => SMOOTH_DATUM_MEM_TORUS_SOBOLEV s a.val a.property.smooth a.property.periodic)
  have hc := modeEnergy_summable a
  have hs (i : Fin 3) : Summable (fun k : Frequency => modeEnergy a (k, i)) :=
    hc.comp_injective (fun k l h => congrArg Prod.fst h)
  calc
    _ = ∑ i : Fin 3, ∫ x in unitCube, (a.val x i) ^ 2 := by
      unfold physicalEnergy
      exact integral_finsetSum Finset.univ fun i _ =>
        (((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).continuous.comp
          a.property.smooth.continuous).pow 2).continuousOn.integrableOn_compact isCompact_unitCube
    _ = ∑ i : Fin 3, ∑' k : Frequency, modeEnergy a (k, i) := by
      apply Finset.sum_congr rfl
      intro i _
      have h := critical_smoothFourierSynthesis_component_parseval c hr
        (datumFourierCoeff_reality a.val) i
      rw [show smoothFourierSynthesis c = a.val from
        MethbokeAddon.WeakFouriermanB.smoothFourierSynthesis_datum_eq _ a.property.smooth
          a.property.periodic] at h
      exact h
    _ = ∑' k : Frequency, ∑ i : Fin 3, modeEnergy a (k, i) :=
      (Summable.tsum_finsetSum (fun i _ => hs i)).symm
    _ = _ := by simpa only [tsum_fintype] using hc.tsum_prod.symm

/-- The order-`m` Sobolev energy bounds the omitted kinetic energy after
multiplication by the `m`-th power of the cutoff eigenvalue. -/
theorem weighted_prefix_tail_bounded (a : SmoothDatum) (m : ℕ := 2) :
    ∃ C : ℝ, ∀ n : ℕ, cutoffEigenvalue n ^ m *
      (physicalEnergy a.val - prefixEnergy a n) ≤ C := by
  classical
  let g (ki : FourierIndex) := ‖sobolevWeightedCoeff m (datumFourierCoeff a.val) ki‖ ^ 2
  have hg : Summable g := by
    have h := (SMOOTH_DATUM_MEM_TORUS_SOBOLEV m a.val a.property.smooth
      a.property.periodic).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simpa [g, Real.rpow_two] using h
  refine ⟨∑' ki, g ki, fun n => ?_⟩
  let L := cutoffEigenvalue n
  let s := (cutoffModes (n + 1)).product (Finset.univ : Finset (Fin 3))
  let p (ki : FourierIndex) := if ki ∈ s then L ^ m * modeEnergy a ki else 0
  have hout (ki) (hk : ki ∉ s) : p ki = 0 := if_neg hk
  have hp : Summable p := (hasSum_sum_of_ne_finset_zero hout).summable
  have hsum : ∑' ki, p ki = L ^ m * prefixEnergy a n := by
    rw [(hasSum_sum_of_ne_finset_zero hout).tsum_eq, Finset.sum_congr rfl
      (fun ki (hki : ki ∈ s) => (show p ki = _ from if_pos hki))]
    rw [← Finset.mul_sum]
    dsimp only [s]
    exact congrArg (fun x : ℝ => L ^ m * x) (Finset.sum_product _ _ (modeEnergy a))
  have hpoint (ki : FourierIndex) : L ^ m * modeEnergy a ki ≤ p ki + g ki := by
    rcases ki with ⟨k, i⟩
    by_cases hk : k ∈ cutoffModes (n + 1)
    · have hki : (k,i) ∈ s := Finset.mem_product.mpr ⟨hk, Finset.mem_univ _⟩
      simp only [p, if_pos hki, le_add_iff_nonneg_right]
      exact sq_nonneg _
    · have hki : (k,i) ∉ s := fun h => hk (Finset.mem_product.mp h).1
      rw [hout _ hki, zero_add]
      by_cases hz : k = 0
      · subst k
        simp [modeEnergy, smoothSigmaZero_fourier_meanZero a.property i, g]
      have hfreq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (galerkinFreqSq k : ℝ) := by
        exact_mod_cast (lt_of_not_ge (fun h => hk (mem_cutoffModes_of_freqSq_le hz h))).le
      have hw : L ≤ torusSobolevWeight k ^ 2 := by
        have hsq : 0 ≤ (galerkinFreqSq k : ℝ) := by
          exact_mod_cast galerkinFreqSq_nonneg k
        unfold torusSobolevWeight
        rw [Real.sq_sqrt (by positivity)]
        exact le_trans (mul_le_mul_of_nonneg_left hfreq (sq_nonneg _)) (le_add_of_nonneg_left zero_le_one)
      have hmul := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (show 0 ≤ L by dsimp [L, cutoffEigenvalue]; positivity) hw m)
        (Complex.normSq_nonneg (datumFourierCoeff a.val k i))
      have hswap : (torusSobolevWeight k ^ 2) ^ m = (torusSobolevWeight k ^ m) ^ 2 := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      rw [hswap] at hmul
      simpa [g, modeEnergy, sobolevWeightedCoeff, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (torusSobolevWeight_pos k),
        Complex.normSq_eq_norm_sq, mul_pow] using hmul
  have h := Summable.tsum_le_tsum hpoint ((modeEnergy_summable a).mul_left (L ^ m)) (hp.add hg)
  rw [tsum_mul_left, hp.tsum_add hg, hsum, ← modeEnergy_sum] at h
  change L ^ m * (physicalEnergy a.val - prefixEnergy a n) ≤ _
  linarith

/-- Rapid spectral decay makes the weighted omitted energy tend to zero.
Order `m + 1` supplies the extra inverse eigenvalue. -/
theorem tendsto_weighted_prefix_tail (a : SmoothDatum) (m : ℕ) :
    Tendsto (fun n => cutoffEigenvalue n ^ m * (physicalEnergy a.val - prefixEnergy a n))
      atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := weighted_prefix_tail_bounded a (m + 1)
  have hL : Tendsto cutoffEigenvalue atTop atTop :=
    Tendsto.const_mul_atTop (by positivity : 0 < (2 * Real.pi) ^ 2)
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  apply squeeze_zero _ _ (hL.const_div_atTop C)
  · intro n
    exact mul_nonneg (by dsimp [cutoffEigenvalue]; positivity)
      (sub_nonneg.mpr (coefficientEnergy_initial_cutoff_le _ _ a.property.smooth.continuous))
  · intro n
    apply (le_div_iff₀ (show 0 < cutoffEigenvalue n by dsimp [cutoffEigenvalue]; positivity)).mpr
    simpa only [pow_succ, mul_right_comm] using hC n

/-- Native action run to the waiting time of its own spherical projection. -/
def prefixBudgetAction (ν : ℝ) (hν : 0 < ν) (n : ℕ) (a : SmoothDatum) : ℝ≥0∞ :=
  action (torusDensity ν hν a) (prefixWindow ν a n) n

theorem prefixBudgetAction_le (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ) :
    prefixBudgetAction ν hν n a ≤ torusBudgetAction ν hν n a :=
  lintegral_mono_set (Icc_subset_Icc_right (prefixWindow_le ν hν a n))

/-- The extra action on the full QFB horizon tends to zero for each smooth
datum, even if the actions themselves escape to infinity. -/
theorem tendsto_torusBudgetAction_sub_prefix (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) :
    Tendsto (fun n => torusBudgetAction ν hν n a - prefixBudgetAction ν hν n a)
      atTop (nhds 0) := by
  let c := physicalEnergy a.val ^ 3 / (4 * Real.pi ^ 2 * ν ^ 8)
  have ht := ENNReal.tendsto_ofReal ((tendsto_weighted_prefix_tail a 2).mul_const c)
  rw [zero_mul, ENNReal.ofReal_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun n => bot_le) _
  intro n
  apply tsub_le_iff_right.mpr
  rw [add_comm]
  apply (torusBudgetAction_le_prefix_add_tail ν hν a n).trans
  apply add_le_add le_rfl
  apply ENNReal.ofReal_le_ofReal
  dsimp only [c]
  exact le_of_eq (by ring)

/-- The extra action from the original waiting time is bounded simultaneously at
every cutoff by a finite constant depending on the smooth datum and viscosity. -/
theorem torusBudgetAction_le_prefix_add_const (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) :
    ∃ C : ℝ, ∀ n, torusBudgetAction ν hν n a ≤ prefixBudgetAction ν hν n a + ENNReal.ofReal C := by
  obtain ⟨D, hD⟩ := weighted_prefix_tail_bounded a
  let E := physicalEnergy a.val
  have hE : 0 ≤ E := (coefficientEnergy_nonneg _ _).trans
    (coefficientEnergy_initial_cutoff_le 1 _ a.property.smooth.continuous)
  refine ⟨E ^ 3 * D / (4 * Real.pi ^ 2 * ν ^ 8), fun n => ?_⟩
  apply (torusBudgetAction_le_prefix_add_tail ν hν a n).trans
  apply add_le_add le_rfl
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (by positivity)
  change cutoffEigenvalue n ^ 2 * E ^ 3 * (E - prefixEnergy a n) ≤ _
  rw [mul_comm (cutoffEigenvalue n ^ 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hD n) (by positivity)

/-- The cylinder budgets detect the same global regularity event. -/
theorem torus_regular_iff_prefix_sup_lt_top (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) :
    Regular3 ν a.val ↔ (⨆ n, prefixBudgetAction ν hν n a) < ⊤ := by
  rw [T3_REGULAR_IFF_QFB_SUP_ACTION_LT_TOP ν hν a]
  change ((⨆ n, torusBudgetAction ν hν n a) < ⊤) ↔ _
  constructor
  · intro h
    exact (iSup_mono (prefixBudgetAction_le ν hν a)).trans_lt h
  · intro h
    obtain ⟨C, hC⟩ := torusBudgetAction_le_prefix_add_const ν hν a
    apply lt_of_le_of_lt (iSup_le (fun n => (hC n).trans (add_le_add
      (le_iSup (fun j => prefixBudgetAction ν hν j a) n) le_rfl)))
    exact ENNReal.add_lt_top.mpr ⟨h, ENNReal.ofReal_lt_top⟩

/-- On every singular datum the entire sequence of projected-horizon actions escapes. -/
theorem prefixBudgetAction_escape (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (hinf : (⨆ n, prefixBudgetAction ν hν n a) = ∞) :
    Tendsto (fun n => prefixBudgetAction ν hν n a) atTop (nhds ∞) := by
  have hfull : (⨆ n, torusBudgetAction ν hν n a) = ∞ := by
    exact top_unique (hinf ▸ iSup_mono (prefixBudgetAction_le ν hν a))
  have hescape := torusBudgetAction_escape ν hν a hfull
  obtain ⟨C, hC⟩ := torusBudgetAction_le_prefix_add_const ν hν a
  apply tendsto_order.mpr
  refine ⟨fun M hM => ?_, fun _ h => False.elim (not_top_lt h)⟩
  have hfin := ENNReal.add_lt_top.mpr ⟨hM, ENNReal.ofReal_lt_top (r := C)⟩
  filter_upwards [hescape.eventually (eventually_gt_nhds hfin)] with n hn
  by_contra! hsmall
  exact (not_le_of_gt hn) ((hC n).trans (add_le_add hsmall le_rfl))

theorem prefixBudgetAction_escape_of_torus_sup_eq_top (ν : ℝ) (hν : 0 < ν)
    (a : SmoothDatum) (hfull : (⨆ n, torusBudgetAction ν hν n a) = ∞) :
    Tendsto (fun n => prefixBudgetAction ν hν n a) atTop (nhds ∞) := by
  apply prefixBudgetAction_escape
  by_contra h
  have hreg := (torus_regular_iff_prefix_sup_lt_top ν hν a).mpr (lt_top_iff_ne_top.mpr h)
  exact (T3_REGULAR_IFF_QFB_SUP_ACTION_LT_TOP ν hν a |>.mp hreg).ne hfull

/-- The action at a fixed horizon depends only on the physical Fourier
coefficients retained by that cutoff. -/
theorem torusAction_congr (ν : ℝ) (hν : 0 < ν) (n : ℕ) (T : ℝ) {a b : SmoothDatum}
    (hab : ∀ k ∈ cutoffModes (n + 1), datumFourierCoeff a.val k = datumFourierCoeff b.val k) :
    action (torusDensity ν hν a) T n = action (torusDensity ν hν b) T n := by
  let g := canonicalFamily ν hν a n
  let f := canonicalFamily ν hν b n
  let g' : GalerkinSolution ν b.val (n+1) :=
    { g with
      initial_integrable := f.initial_integrable
      initial := fun k i => by
        rw [g.initial]
        by_cases hk : k ∈ cutoffModes (n + 1)
        · rw [hab k hk]
        · simp [hk] }
  have heq : EqOn g.coeff f.coeff (Ici 0) := g'.coeff_unique_forward f
  unfold action
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change ENNReal.ofReal (coefficientDissipation _ (g.coeff t) ^ 2 / _) =
    ENNReal.ofReal (coefficientDissipation _ (f.coeff t) ^ 2 / _)
  rw [heq ht.1]

/-- Both the stopping time and integrand depend only on the indicated finite
Fourier coordinates. Forward uniqueness is applied to the native Galerkin ODE. -/
theorem prefixBudgetAction_congr (ν : ℝ) (hν : 0 < ν) (n : ℕ) {a b : SmoothDatum}
    (hab : ∀ k ∈ cutoffModes (n + 1), datumFourierCoeff a.val k = datumFourierCoeff b.val k) :
    prefixBudgetAction ν hν n a = prefixBudgetAction ν hν n b := by
  have henergy : prefixEnergy a n = prefixEnergy b n := by
    unfold prefixEnergy coefficientEnergy
    exact Finset.sum_congr rfl fun k hk => by rw [hab k hk]
  unfold prefixBudgetAction
  have hw : prefixWindow ν a n = prefixWindow ν b n := by
    unfold prefixWindow
    rw [henergy]
  rw [hw]
  exact torusAction_congr ν hν n _ hab

#print axioms torusBudgetAction_le_prefix_add_tail
#print axioms weighted_prefix_tail_bounded
#print axioms tendsto_weighted_prefix_tail
#print axioms tendsto_torusBudgetAction_sub_prefix
#print axioms torus_regular_iff_prefix_sup_lt_top
#print axioms prefixBudgetAction_escape
#print axioms prefixBudgetAction_escape_of_torus_sup_eq_top
#print axioms prefixBudgetAction_congr

end
end StrongMeasureman
