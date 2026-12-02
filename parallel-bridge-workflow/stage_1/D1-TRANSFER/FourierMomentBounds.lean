import ModifiedNSE.Euclidean

open MeasureTheory
open scoped ENNReal BigOperators

namespace D1Transfer
open ModifiedNSE

/-- Zero and higher angular Fourier moments control each intermediate one. -/
theorem spectralMoment_le_zero_add {d m n : ℕ} (hmn : m ≤ n)
    (c : Euclidean.Spectrum d) (hc : ∀ i, Measurable (fun x => c x i)) :
    Euclidean.spectralMoment m c ≤
      Euclidean.spectralMoment 0 c + Euclidean.spectralMoment n c := by
  let energy : Euclidean.Space d → ℝ≥0∞ :=
    fun x => ∑ i : Fin d, ENNReal.ofReal (‖c x i‖ ^ 2)
  have he : Measurable energy := by
    change Measurable (fun x => ∑ i : Fin d, ENNReal.ofReal (‖c x i‖ ^ 2))
    exact Finset.measurable_sum _ fun i _ => ((hc i).norm.pow_const 2).ennreal_ofReal
  have hp (x : Euclidean.Space d) :
      ENNReal.ofReal (‖x‖ ^ m) ≤ 1 + ENNReal.ofReal (‖x‖ ^ n) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (pow_nonneg (norm_nonneg _) _)]
    apply ENNReal.ofReal_le_ofReal
    by_cases h : ‖x‖ ≤ 1
    · exact (pow_le_one₀ (norm_nonneg _) h).trans (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _))
    · exact (pow_le_pow_right₀ (le_of_not_ge h) hmn).trans (le_add_of_nonneg_left zero_le_one)
  unfold Euclidean.spectralMoment
  simp only [pow_zero, ENNReal.ofReal_one, one_mul, ← mul_add]
  gcongr
  change (∫⁻ x, ENNReal.ofReal (‖x‖ ^ m) * energy x) ≤
    (∫⁻ x, energy x) + ∫⁻ x, ENNReal.ofReal (‖x‖ ^ n) * energy x
  rw [← lintegral_add_left he]
  apply lintegral_mono
  intro x
  simpa only [add_mul, one_mul] using (show ENNReal.ofReal (‖x‖ ^ m) * energy x ≤ (1 + ENNReal.ofReal (‖x‖ ^ n)) * energy x by gcongr; exact hp x)

#print axioms spectralMoment_le_zero_add
/-- For a measurable spectral profile, compact-window bounds at even orders
supply compact-window bounds at all orders. -/
theorem spectralWindowBounds_of_even {d : ℕ} (τ : ℝ≥0∞)
    (c : ℝ → Euclidean.Spectrum d)
    (hc : ∀ t i, Measurable (fun x => c t x i))
    (bounds : ∀ k : ℕ, Physical.CompactWindowBounds
      (fun t => Euclidean.spectralMoment (2 * k) (c t)) τ) :
    ∀ m : ℕ, Physical.CompactWindowBounds
      (fun t => Euclidean.spectralMoment m (c t)) τ := by
  intro m H hH hτ
  obtain ⟨K0, hK0, h0⟩ := bounds 0 H hH hτ
  obtain ⟨Km, hKm, hm⟩ := bounds m H hH hτ
  refine ⟨K0 + Km, ENNReal.add_lt_top.mpr ⟨hK0, hKm⟩, ?_⟩
  intro t ht
  exact (spectralMoment_le_zero_add (by omega : m ≤ 2 * m) (c t) (hc t)).trans
    (add_le_add (by simpa only [mul_zero] using h0 t ht) (hm t ht))

#print axioms spectralWindowBounds_of_even

/-- The project angular Fourier transform is measurable on each finite slice. -/
theorem measurable_angularFourier {d : ℕ} (v : Euclidean.Field d)
    (h : Euclidean.FiniteSlice v) (i : Fin d) :
    Measurable (fun x => Euclidean.angularFourier v h x i) := by
  unfold Euclidean.angularFourier
  let F : Lp ℂ 2 (volume : Measure (Euclidean.Space d)) :=
    (Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ)
      ((h i).toLp (Euclidean.vectorComponent v i))
  exact (Lp.stronglyMeasurable F).measurable.comp
    (continuous_id.const_smul ((2 * Real.pi)⁻¹ : ℝ)).measurable

/-- On the native Euclidean front it suffices to check even field moments. -/
theorem fieldWindowBounds_of_even {d : ℕ} (τ : ℝ≥0∞)
    (u : Euclidean.Velocity d)
    (bounds : ∀ k : ℕ, Physical.CompactWindowBounds
      (fun t => Euclidean.fieldMoment (2 * k) (u t)) τ) :
    ∀ m : ℕ, Physical.CompactWindowBounds
      (fun t => Euclidean.fieldMoment m (u t)) τ := by
  classical
  intro m H hH hτ
  obtain ⟨K0, hK0, h0⟩ := bounds 0 H hH hτ
  obtain ⟨Km, hKm, hm⟩ := bounds m H hH hτ
  refine ⟨K0 + Km, ENNReal.add_lt_top.mpr ⟨hK0, hKm⟩, ?_⟩
  intro t ht
  have hz : Euclidean.fieldMoment 0 (u t) ≤ K0 := by
    simpa only [mul_zero] using h0 t ht
  have hs : Euclidean.FiniteSlice (u t) := by
    by_contra hn
    rw [Euclidean.fieldMoment, dif_neg hn] at hz
    exact (not_le_of_gt hK0) hz
  have hmid : Euclidean.fieldMoment m (u t) ≤
      Euclidean.fieldMoment 0 (u t) + Euclidean.fieldMoment (2 * m) (u t) := by
    simp only [Euclidean.fieldMoment, dif_pos hs]
    exact spectralMoment_le_zero_add (by omega)
      (Euclidean.angularFourier (u t) hs) (measurable_angularFourier (u t) hs)
  exact hmid.trans (add_le_add hz (hm t ht))

#print axioms fieldWindowBounds_of_even

/-- The angular-frequency dilation contributes the usual volume factor. -/
theorem angular_dilation_lintegral {d : ℕ}
    (f : Euclidean.Space d → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f ((2 * Real.pi)⁻¹ • x)) =
      ENNReal.ofReal ((2 * Real.pi) ^ d) * ∫⁻ x, f x := by
  let r : ℝ := 2 * Real.pi
  have hr : 0 < r := by dsimp [r]; positivity
  have hm : Measurable (fun x : Euclidean.Space d => r⁻¹ • x) :=
    (continuous_id.const_smul r⁻¹).measurable
  change (∫⁻ x, f (r⁻¹ • x)) = ENNReal.ofReal (r ^ d) * ∫⁻ x, f x
  rw [← lintegral_map hf hm, Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'),
    lintegral_smul_measure]
  simp [finrank_euclideanSpace, inv_pow, abs_of_nonneg (pow_nonneg hr.le _)]

#print axioms angular_dilation_lintegral

private theorem lp_lintegral_sq {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (Euclidean.Space d))) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2)) = ‖f‖ₑ ^ 2 := by
  rw [Lp.enorm_def, eLpNorm_eq_eLpNorm' (by norm_num) (by simp), eLpNorm']
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- At order zero the angular Fourier moment is the physical squared L2 norm. -/
theorem fieldMoment_zero_eq_energy {d : ℕ} (v : Euclidean.Field d)
    (hv : Euclidean.FiniteSlice v) :
    Euclidean.fieldMoment 0 v = ∫⁻ x, ENNReal.ofReal (‖v x‖ ^ 2) := by
  let V (i : Fin d) : Lp ℂ 2 (volume : Measure (Euclidean.Space d)) :=
    (hv i).toLp (Euclidean.vectorComponent v i)
  let F (i : Fin d) : Lp ℂ 2 (volume : Measure (Euclidean.Space d)) :=
    (Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ) (V i)
  let g (x : Euclidean.Space d) := ∑ i : Fin d, ENNReal.ofReal (‖F i x‖ ^ 2)
  have hg : Measurable g :=
    Finset.measurable_sum _ fun i _ =>
      ((Lp.stronglyMeasurable (F i)).measurable.norm.pow_const 2).ennreal_ofReal
  have hr : 0 < (2 * Real.pi) ^ d := by positivity
  have hscale : ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
      ENNReal.ofReal ((2 * Real.pi) ^ d) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne',
      ENNReal.ofReal_one]
  rw [Euclidean.fieldMoment, dif_pos hv]
  simp only [Euclidean.spectralMoment, pow_zero, ENNReal.ofReal_one, one_mul]
  change ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
    (∫⁻ x, g ((2 * Real.pi)⁻¹ • x)) = _
  rw [angular_dilation_lintegral g hg, ← mul_assoc, hscale, one_mul]
  change (∫⁻ x, ∑ i : Fin d, ENNReal.ofReal (‖F i x‖ ^ 2)) = _
  rw [lintegral_finsetSum _ (fun i _ =>
    ((Lp.stronglyMeasurable (F i)).measurable.norm.pow_const 2).ennreal_ofReal)]
  have he (i : Fin d) : (∫⁻ x, ENNReal.ofReal (‖F i x‖ ^ 2)) =
      ∫⁻ x, ENNReal.ofReal (‖Euclidean.vectorComponent v i x‖ ^ 2) := by
    rw [lp_lintegral_sq, show ‖F i‖ₑ = ‖V i‖ₑ from
      (by
        rw [← ofReal_norm, ← ofReal_norm]
        exact congrArg ENNReal.ofReal ((Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ).norm_map (V i))),
      ← lp_lintegral_sq]
    exact lintegral_congr_ae ((hv i).coeFn_toLp.mono fun _ hx => congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ 2)) hx)
  simp_rw [he]
  rw [← lintegral_finsetSum' _ (fun i _ =>
    ((hv i).aestronglyMeasurable.aemeasurable.norm.pow_const 2).ennreal_ofReal)]
  apply lintegral_congr
  intro x
  rw [EuclideanSpace.norm_sq_eq, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [Euclidean.vectorComponent]

#print axioms fieldMoment_zero_eq_energy

/-- Express native moments in Mathlib's standard Fourier frequency variable. -/
theorem fieldMoment_eq_standard_fourier {d m : ℕ} (v : Euclidean.Field d)
    (hv : Euclidean.FiniteSlice v) :
    Euclidean.fieldMoment m v =
      ∫⁻ x : Euclidean.Space d, ENNReal.ofReal (‖(2 * Real.pi) • x‖ ^ m) *
        ∑ i : Fin d, ENNReal.ofReal
          (‖(Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ)
            ((hv i).toLp (Euclidean.vectorComponent v i)) x‖ ^ 2) := by
  let r : ℝ := 2 * Real.pi
  have hr : 0 < r := by dsimp [r]; positivity
  let F (i : Fin d) : Lp ℂ 2 (volume : Measure (Euclidean.Space d)) :=
    (Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ) ((hv i).toLp (Euclidean.vectorComponent v i))
  let g (x : Euclidean.Space d) := ENNReal.ofReal (‖r • x‖ ^ m) *
    ∑ i : Fin d, ENNReal.ofReal (‖F i x‖ ^ 2)
  have hg : Measurable g :=
    (((continuous_id.const_smul r).norm.pow m).measurable.ennreal_ofReal).mul
      (Finset.measurable_sum _ fun i _ =>
        ((Lp.stronglyMeasurable (F i)).measurable.norm.pow_const 2).ennreal_ofReal)
  have hscale : ENNReal.ofReal ((r ^ d)⁻¹) * ENNReal.ofReal (r ^ d) = 1 := by
    have hpos : 0 < r ^ d := pow_pos hr _
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne',
      ENNReal.ofReal_one]
  rw [Euclidean.fieldMoment, dif_pos hv]
  change ENNReal.ofReal ((r ^ d)⁻¹) *
    (∫⁻ x, ENNReal.ofReal (‖x‖ ^ m) *
      ∑ i : Fin d, ENNReal.ofReal (‖F i (r⁻¹ • x)‖ ^ 2)) = ∫⁻ x, g x
  have hintegrand (x : Euclidean.Space d) : ENNReal.ofReal (‖x‖ ^ m) *
      (∑ i : Fin d, ENNReal.ofReal (‖F i (r⁻¹ • x)‖ ^ 2)) = g (r⁻¹ • x) := by
    simp [g, smul_smul, mul_inv_cancel₀ hr.ne']
  simp_rw [hintegrand]
  rw [angular_dilation_lintegral g hg, ← mul_assoc, hscale, one_mul]

#print axioms fieldMoment_eq_standard_fourier

/-- Even native moments are sums of squared norms of weighted Fourier
components. The weights are in the standard Mathlib frequency variable. -/
theorem fieldMoment_even_eq_weighted_lintegral {d k : ℕ} (v : Euclidean.Field d)
    (hv : Euclidean.FiniteSlice v) :
    Euclidean.fieldMoment (2 * k) v =
      ∑ i : Fin d, ∫⁻ x : Euclidean.Space d, ENNReal.ofReal
        (‖(‖(2 * Real.pi) • x‖ ^ k) •
          (Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ)
            ((hv i).toLp (Euclidean.vectorComponent v i)) x‖ ^ 2) := by
  let F (i : Fin d) : Lp ℂ 2 (volume : Measure (Euclidean.Space d)) :=
    (Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ) ((hv i).toLp (Euclidean.vectorComponent v i))
  let w (x : Euclidean.Space d) : ℝ := ‖(2 * Real.pi) • x‖ ^ k
  have hw : Continuous w := ((continuous_id.const_smul (2 * Real.pi)).norm).pow _
  have hm (i : Fin d) : Measurable (fun x => ENNReal.ofReal (‖w x • F i x‖ ^ 2)) :=
    ((hw.measurable.smul (Lp.stronglyMeasurable (F i)).measurable).norm.pow_const 2).ennreal_ofReal
  rw [fieldMoment_eq_standard_fourier v hv, ← lintegral_finsetSum _ (fun i _ => hm i)]
  apply lintegral_congr
  intro x
  change ENNReal.ofReal (‖(2 * Real.pi) • x‖ ^ (2 * k)) *
      ∑ i : Fin d, ENNReal.ofReal (‖F i x‖ ^ 2) =
    ∑ i : Fin d, ENNReal.ofReal (‖w x • F i x‖ ^ 2)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_smul (w x) (F i x), Real.norm_of_nonneg (show 0 ≤ w x from pow_nonneg (norm_nonneg _) _), mul_pow,
    ← ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _)]
  rw [Nat.mul_comm 2 k, pow_mul]

#print axioms fieldMoment_even_eq_weighted_lintegral

/-- The weighted (L^2) seminorms, even when infinite, give the native
even Fourier moment after squaring and summing over the coordinates. -/
theorem fieldMoment_even_eq_weighted_eLpNorm {d k : ℕ} (v : Euclidean.Field d)
    (hv : Euclidean.FiniteSlice v) :
    Euclidean.fieldMoment (2 * k) v =
      ∑ i : Fin d, (eLpNorm (fun x : Euclidean.Space d =>
        (‖(2 * Real.pi) • x‖ ^ k) •
          (Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ)
            ((hv i).toLp (Euclidean.vectorComponent v i)) x) 2 volume) ^ 2 := by
  rw [fieldMoment_even_eq_weighted_lintegral v hv]
  apply Finset.sum_congr rfl
  intro i _
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by simp), eLpNorm']
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num only [one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  apply lintegral_congr
  intro x
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] ; first | rfl | norm_num

#print axioms fieldMoment_even_eq_weighted_eLpNorm

/-- Uniform componentwise weighted (L^2) bounds on each finite window
supply all native field-moment bounds. The single component bound may
depend on the order and window, but not on time within the window. -/
theorem fieldWindowBounds_of_weighted_fourier {d : ℕ} (τ : ℝ≥0∞)
    (u : Euclidean.Velocity d)
    (finite : ∀ t, Euclidean.Active τ t → Euclidean.FiniteSlice (u t))
    (bounds : ∀ (k : ℕ) (H : ℝ), 0 ≤ H → ENNReal.ofReal H < τ →
      ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ t ∈ Set.Icc (0 : ℝ) H,
        ∀ (h : Euclidean.FiniteSlice (u t)) (i : Fin d),
          eLpNorm (fun x : Euclidean.Space d =>
            (‖(2 * Real.pi) • x‖ ^ k) •
              (Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ)
                ((h i).toLp (Euclidean.vectorComponent (u t) i)) x) 2 volume ≤ K) :
    ∀ m : ℕ, Physical.CompactWindowBounds
      (fun t => Euclidean.fieldMoment m (u t)) τ := by
  apply fieldWindowBounds_of_even τ u
  intro k H hH hτ
  obtain ⟨K, hK, hbound⟩ := bounds k H hH hτ
  refine ⟨∑ _ : Fin d, K ^ 2, ENNReal.sum_lt_top.mpr (fun _ _ =>
    ENNReal.pow_lt_top hK), ?_⟩
  intro t ht
  have hf := finite t ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hτ⟩
  change Euclidean.fieldMoment (2 * k) (u t) ≤ _
  rw [fieldMoment_even_eq_weighted_eLpNorm (u t) hf]
  apply Finset.sum_le_sum
  intro i _
  exact pow_le_pow_left' (hbound t ht hf i) 2

#print axioms fieldWindowBounds_of_weighted_fourier

/-- A standard Bessel-weighted bound controls the angular moment seminorm. -/
theorem angular_eLpNorm_le_bessel {d k : ℕ}
    (F : Euclidean.Space d → ℂ) :
    eLpNorm (fun x : Euclidean.Space d => (‖(2 * Real.pi) • x‖ ^ k) • F x) 2 volume ≤
      ENNReal.ofReal ((2 * Real.pi) ^ k) *
        eLpNorm (fun x : Euclidean.Space d => ((1 + ‖x‖ ^ 2) ^ k : ℝ) • F x) 2 volume := by
  let c : ℝ := (2 * Real.pi) ^ k
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let G (x : Euclidean.Space d) := ((1 + ‖x‖ ^ 2) ^ k : ℝ) • F x
  change _ ≤ ENNReal.ofReal c * eLpNorm G 2 volume
  have hc' : ENNReal.ofReal c = ‖c‖ₑ := by rw [← ofReal_norm, Real.norm_of_nonneg hc]
  rw [hc']
  rw [← eLpNorm_const_smul]
  apply eLpNorm_mono
  intro x
  have hx : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1 / 2)]
  simp only [Pi.smul_apply, G, norm_smul, Real.norm_of_nonneg hc,
    Real.norm_of_nonneg (pow_nonneg (by positivity : 0 ≤ 1 + ‖x‖ ^ 2) _)]
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
    Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi * ‖x‖) ^ k), mul_pow]
  dsimp [c]
  rw [mul_assoc]
  gcongr

#print axioms angular_eLpNorm_le_bessel

/-- Uniform Bessel-weighted bounds on finite time windows imply the
full native Fourier-moment window condition. -/
theorem fieldWindowBounds_of_bessel_fourier {d : ℕ} (τ : ℝ≥0∞)
    (u : Euclidean.Velocity d)
    (finite : ∀ t, Euclidean.Active τ t → Euclidean.FiniteSlice (u t))
    (bounds : ∀ (k : ℕ) (H : ℝ), 0 ≤ H → ENNReal.ofReal H < τ →
      ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ t ∈ Set.Icc (0 : ℝ) H,
        ∀ (h : Euclidean.FiniteSlice (u t)) (i : Fin d),
          eLpNorm (fun x : Euclidean.Space d =>
            ((1 + ‖x‖ ^ 2) ^ k : ℝ) •
              (Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ)
                ((h i).toLp (Euclidean.vectorComponent (u t) i)) x) 2 volume ≤ K) :
    ∀ m : ℕ, Physical.CompactWindowBounds
      (fun t => Euclidean.fieldMoment m (u t)) τ := by
  apply fieldWindowBounds_of_weighted_fourier τ u finite
  intro k H hH hτ
  obtain ⟨K, hK, hbound⟩ := bounds k H hH hτ
  refine ⟨ENNReal.ofReal ((2 * Real.pi) ^ k) * K,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK, ?_⟩
  intro t ht h i
  exact (angular_eLpNorm_le_bessel (k := k) _).trans
    (mul_le_mul_right (hbound t ht h i) _)

#print axioms fieldWindowBounds_of_bessel_fourier


/-- Each component weighted L² norm is bounded by the square root of the
native even moment. This uses the native angular frequency convention. -/
theorem weighted_fourier_le_fieldMoment {d k : ℕ} (v : Euclidean.Field d)
    (hv : Euclidean.FiniteSlice v) (i : Fin d) :
    (eLpNorm (fun x : Euclidean.Space d =>
        (‖(2 * Real.pi) • x‖ ^ k) •
          (Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ)
            ((hv i).toLp (Euclidean.vectorComponent v i)) x) 2 volume) ^ 2 ≤
      Euclidean.fieldMoment (2 * k) v := by
  rw [fieldMoment_even_eq_weighted_eLpNorm v hv]
  exact Finset.single_le_sum (f := fun j : Fin d =>
    (eLpNorm (fun x : Euclidean.Space d =>
        (‖(2 * Real.pi) • x‖ ^ k) •
          (Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ)
            ((hv j).toLp (Euclidean.vectorComponent v j)) x) 2 volume) ^ 2)
    (fun _ _ => bot_le) (Finset.mem_univ i)

/-- The native compact-window condition in particular gives uniform
weighted Plancherel bounds for every component. -/
theorem weighted_fourier_windows_of_fieldMoment {d : ℕ} (τ : ℝ≥0∞)
    (u : Euclidean.Velocity d)
    (bounds : ∀ m : ℕ, Physical.CompactWindowBounds
      (fun t => Euclidean.fieldMoment m (u t)) τ) :
    ∀ (k : ℕ) (H : ℝ), 0 ≤ H → ENNReal.ofReal H < τ →
      ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ t ∈ Set.Icc (0 : ℝ) H,
        ∀ (h : Euclidean.FiniteSlice (u t)) (i : Fin d),
          (eLpNorm (fun x : Euclidean.Space d =>
            (‖(2 * Real.pi) • x‖ ^ k) •
              (Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ)
                ((h i).toLp (Euclidean.vectorComponent (u t) i)) x) 2 volume) ^ 2 ≤ K := by
  intro k H hH hτ
  obtain ⟨K, hK, hb⟩ := bounds (2 * k) H hH hτ
  exact ⟨K, hK, fun t ht h i =>
    (weighted_fourier_le_fieldMoment (u t) h i).trans (hb t ht)⟩

#print axioms weighted_fourier_le_fieldMoment
#print axioms weighted_fourier_windows_of_fieldMoment


/-- Finite native even moments put every angular-weighted Fourier
component in L². -/
theorem memLp_weighted_fourier_of_fieldMoment {d k : ℕ} (v : Euclidean.Field d)
    (hv : Euclidean.FiniteSlice v) (i : Fin d) (h : Euclidean.fieldMoment (2 * k) v < ⊤) :
    MemLp (fun x : Euclidean.Space d =>
      (‖(2 * Real.pi) • x‖ ^ k) •
        (Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ)
          ((hv i).toLp (Euclidean.vectorComponent v i)) x) 2 volume := by
  let F := (Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ)
    ((hv i).toLp (Euclidean.vectorComponent v i))
  have hw : Continuous (fun x : Euclidean.Space d => ‖(2 * Real.pi) • x‖ ^ k) :=
    ((continuous_id.const_smul (2 * Real.pi)).norm).pow _
  refine ⟨hw.aestronglyMeasurable.smul (Lp.aestronglyMeasurable F), ?_⟩
  have hf := (weighted_fourier_le_fieldMoment (k := k) v hv i).trans_lt h
  by_contra! htop
  rw [top_unique htop] at hf
  simp at hf

#print axioms memLp_weighted_fourier_of_fieldMoment


/-- The product of standard Fourier differentiation symbols for unit
directions is controlled by the radial angular weight of the same order. -/
theorem directional_fourier_symbols_le_radial {d : ℕ}
    (dirs : List (Euclidean.Space d)) (hdirs : ∀ a ∈ dirs, ‖a‖ ≤ 1)
    (x : Euclidean.Space d) :
    ‖(dirs.map (fun a => (inner ℝ a ((2 * Real.pi) • x) : ℂ) * Complex.I)).prod‖ ≤
      ‖(2 * Real.pi) • x‖ ^ dirs.length := by
  induction dirs with
  | nil => simp
  | cons a rest ih =>
    have ha := hdirs a (by simp)
    have hrest := ih (fun b hb => hdirs b (List.mem_cons_of_mem _ hb))
    have hinner : ‖inner ℝ a ((2 * Real.pi) • x)‖ ≤ ‖(2 * Real.pi) • x‖ :=
      (norm_inner_le_norm a ((2 * Real.pi) • x)).trans
        (mul_le_of_le_one_left (norm_nonneg _) ha)
    simp only [List.map_cons, List.prod_cons, List.length_cons, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, pow_succ']
    exact mul_le_mul hinner hrest (norm_nonneg _) (norm_nonneg _)

/-- Finite native moments control products of unit directional Fourier
derivative symbols in L², including mixed spatial derivatives. -/
theorem memLp_directional_fourier_symbols_of_fieldMoment {d : ℕ}
    (v : Euclidean.Field d) (hv : Euclidean.FiniteSlice v) (i : Fin d)
    (dirs : List (Euclidean.Space d)) (hdirs : ∀ a ∈ dirs, ‖a‖ ≤ 1)
    (h : Euclidean.fieldMoment (2 * dirs.length) v < ⊤) :
    MemLp (fun x : Euclidean.Space d =>
      (dirs.map (fun a => (inner ℝ a ((2 * Real.pi) • x) : ℂ) * Complex.I)).prod *
        (Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ)
          ((hv i).toLp (Euclidean.vectorComponent v i)) x) 2 volume := by
  let F := (Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ)
    ((hv i).toLp (Euclidean.vectorComponent v i))
  have hs : Continuous (fun x : Euclidean.Space d =>
      (dirs.map (fun a => (inner ℝ a ((2 * Real.pi) • x) : ℂ) * Complex.I)).prod) := by
    clear hdirs h
    induction dirs with
    | nil => exact continuous_const
    | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons]
      apply Continuous.mul _ ih
      fun_prop
  refine (memLp_weighted_fourier_of_fieldMoment v hv i h).of_le
    (hs.aestronglyMeasurable.mul (Lp.aestronglyMeasurable F)) ?_
  filter_upwards with x
  rw [norm_mul, norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact mul_le_mul_of_nonneg_right (directional_fourier_symbols_le_radial dirs hdirs x)
    (norm_nonneg _)

#print axioms directional_fourier_symbols_le_radial
#print axioms memLp_directional_fourier_symbols_of_fieldMoment


theorem memLp_inverse_bessel_weight {d : ℕ} {s : ℝ} (hd : (d : ℝ) < 4 * s) :
    MemLp (fun x : Euclidean.Space d => (1 + ‖x‖ ^ 2 : ℝ) ^ (-s)) 2 volume := by
  let invWeight (x : Euclidean.Space d) : ℝ := (1 + ‖x‖ ^ 2) ^ (-s)
  have hc : Continuous invWeight := by
    unfold invWeight
    have hbase : Continuous (fun x : Euclidean.Space d => (1 : ℝ) + ‖x‖ ^ 2) :=
      continuous_const.add (continuous_norm.pow 2)
    exact hbase.rpow_const (fun x => Or.inl (ne_of_gt (by positivity)))
  show MemLp invWeight 2 volume
  have hi : MemLp invWeight 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
    have hr : (Module.finrank ℝ (Euclidean.Space d) : ℝ) < 4 * s := by simpa using hd
    apply (integrable_rpow_neg_one_add_norm_sq (μ := volume) hr).congr
    filter_upwards with x
    have hpos : 0 < (1 : ℝ) + ‖x‖ ^ 2 := by positivity
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), ← Real.rpow_natCast (((1 : ℝ) + ‖x‖ ^ 2) ^ (-s)) 2,
      ← Real.rpow_mul hpos.le]
    congr 1
    norm_num
    ring
  exact hi

/-- A Bessel-weighted L² bound implies L¹ integrability once the inverse
weight is square-integrable. This is the Cauchy–Schwarz step for using
pointwise Fourier inversion and differentiating the inverse transform. -/
theorem integrable_of_bessel_weighted_L2 {d : ℕ} {s : ℝ} (hd : (d : ℝ) < 4 * s)
    (g : Euclidean.Space d → ℂ)
    (hg : MemLp (fun x : Euclidean.Space d => ((1 + ‖x‖ ^ 2) ^ s : ℝ) • g x) 2 volume) :
    Integrable g := by
  let invWeight (x : Euclidean.Space d) : ℝ := (1 + ‖x‖ ^ 2) ^ (-s)
  have hi : MemLp invWeight 2 volume := memLp_inverse_bessel_weight hd
  have hp := hg.smul (r := 1) hi
  apply memLp_one_iff_integrable.mp
  convert hp using 1
  funext x
  change g x = invWeight x • (((1 + ‖x‖ ^ 2) ^ s : ℝ) • g x)
  rw [smul_smul]
  unfold invWeight
  rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, one_smul]

#print axioms integrable_of_bessel_weighted_L2


private theorem integrable_of_native_radial_majorant {d n k : ℕ}
    (hd : (d : ℝ) < 4 * (n : ℝ))
    (v : Euclidean.Field d) (hv : Euclidean.FiniteSlice v) (i : Fin d)
    (g : Euclidean.Space d → ℂ) (hg : AEStronglyMeasurable g volume)
    (hbound : ∀ x, ‖g x‖ ≤ ‖(2 * Real.pi) • x‖ ^ k *
      ‖(Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ)
        ((hv i).toLp (Euclidean.vectorComponent v i)) x‖)
    (h₀ : Euclidean.fieldMoment (2 * k) v < ⊤)
    (h₁ : Euclidean.fieldMoment (2 * (k + 2 * n)) v < ⊤) :
    Integrable g := by
  let F := (Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ)
    ((hv i).toLp (Euclidean.vectorComponent v i))
  let r (x : Euclidean.Space d) := ‖(2 * Real.pi) • x‖
  let f₀ (x : Euclidean.Space d) := (r x ^ k) • F x
  let f₁ (x : Euclidean.Space d) := (r x ^ (k + 2 * n)) • F x
  have hm₀ : MemLp f₀ 2 volume := memLp_weighted_fourier_of_fieldMoment v hv i h₀
  have hm₁ : MemLp f₁ 2 volume := memLp_weighted_fourier_of_fieldMoment v hv i h₁
  have hmaj : MemLp (fun x => (2 : ℝ) ^ n * (‖f₀ x‖ + ‖f₁ x‖)) 2 volume :=
    (hm₀.norm.add hm₁.norm).const_mul _
  apply integrable_of_bessel_weighted_L2 (s := n) hd
  have hcont : Continuous (fun x : Euclidean.Space d => (1 + ‖x‖ ^ 2 : ℝ) ^ n) :=
    (continuous_const.add (continuous_norm.pow 2)).pow n
  simp only [Real.rpow_natCast]
  refine hmaj.of_le (hcont.aestronglyMeasurable.smul hg) ?_
  filter_upwards with x
  have hr0 : 0 ≤ r x := norm_nonneg _
  have hrx : ‖x‖ ≤ r x := by
    unfold r
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [mul_nonneg (sub_nonneg.mpr hpi) (norm_nonneg x)]
  have hrad : (1 + ‖x‖ ^ 2 : ℝ) ^ n ≤ (2 : ℝ) ^ n * (1 + r x ^ (2 * n)) := by
    by_cases h : r x ≤ 1
    · have hbase : 1 + ‖x‖ ^ 2 ≤ 2 := by
        have := pow_le_one₀ (norm_nonneg x) (hrx.trans h) (n := 2)
        linarith
      exact (pow_le_pow_left₀ (by positivity) hbase n).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (pow_nonneg hr0 _)))
    · have hbase : 1 + ‖x‖ ^ 2 ≤ 2 * r x ^ 2 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg x) hrx 2
        have hone := one_le_pow₀ (le_of_not_ge h) (n := 2)
        linarith
      calc
        _ ≤ (2 * r x ^ 2) ^ n := pow_le_pow_left₀ (by positivity) hbase _
        _ = (2 : ℝ) ^ n * r x ^ (2 * n) := by rw [mul_pow, pow_mul]
        _ ≤ (2 : ℝ) ^ n * (1 + r x ^ (2 * n)) := by
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  change ‖((1 + ‖x‖ ^ 2 : ℝ) ^ n) • (g x)‖ ≤
    ‖(2 : ℝ) ^ n * (‖f₀ x‖ + ‖f₁ x‖)‖
  rw [norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ ((2 : ℝ) ^ n * (1 + r x ^ (2 * n))) * (r x ^ k * ‖F x‖) := by
      exact mul_le_mul hrad (hbound x)
        (by positivity) (by positivity)
    _ = _ := by
      simp only [f₀, f₁, norm_smul, Real.norm_of_nonneg (pow_nonneg hr0 _)]
      rw [pow_add]
      ring

/-- Two native even moments imply L¹ integrability of the Fourier
symbol product for any list of unit directions. -/
theorem integrable_directional_fourier_symbols_of_fieldMoments {d n : ℕ}
    (hd : (d : ℝ) < 4 * (n : ℝ))
    (v : Euclidean.Field d) (hv : Euclidean.FiniteSlice v) (i : Fin d)
    (dirs : List (Euclidean.Space d)) (hdirs : ∀ a ∈ dirs, ‖a‖ ≤ 1)
    (h₀ : Euclidean.fieldMoment (2 * dirs.length) v < ⊤)
    (h₁ : Euclidean.fieldMoment (2 * (dirs.length + 2 * n)) v < ⊤) :
    Integrable (fun x : Euclidean.Space d =>
      (dirs.map (fun a => (inner ℝ a ((2 * Real.pi) • x) : ℂ) * Complex.I)).prod *
        (Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ)
          ((hv i).toLp (Euclidean.vectorComponent v i)) x) := by
  apply integrable_of_native_radial_majorant hd v hv i _
    (memLp_directional_fourier_symbols_of_fieldMoment v hv i dirs hdirs h₀).aestronglyMeasurable
    (fun x => ?_) h₀ h₁
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (directional_fourier_symbols_le_radial dirs hdirs x)
    (norm_nonneg _)

#print axioms integrable_directional_fourier_symbols_of_fieldMoments


open scoped FourierTransform
open Real VectorFourier

/-- Differentiating the inverse transform in a fixed direction multiplies
by the positive angular Fourier symbol. -/
theorem directional_derivative_fourierInv {d : ℕ} (f : Euclidean.Space d → ℂ)
    (hf : Integrable f) (hf₁ : Integrable (fun x => ‖x‖ * ‖f x‖))
    (z a : Euclidean.Space d) :
    fderiv ℝ (𝓕⁻ f) z a =
      𝓕⁻ (fun x => ((inner ℝ a ((2 * Real.pi) • x) : ℂ) * Complex.I) * f x) z := by
  let L := innerSL ℝ (E := Euclidean.Space d)
  let D := fourierSMulRight L f
  have hD : Integrable D := by
    refine (hf₁.const_mul (2 * Real.pi * ‖L‖)).mono' hf.aestronglyMeasurable.fourierSMulRight ?_
    filter_upwards with x
    simpa [D, mul_assoc] using norm_fourierSMulRight_le L f x
  have hd := (hasFDerivAt_fourier hf hf₁ (-z)).comp z (hasFDerivAt_id z).neg
  have he : (𝓕⁻ f) = 𝓕 f ∘ Neg.neg := funext (fourierInv_eq_fourier_neg f)
  rw [he]
  have hder := congrArg (fun M : Euclidean.Space d →L[ℝ] ℂ => M a) hd.fderiv
  change _ = (𝓕 D) (-z) (-a) at hder
  rw [hder, fourier_continuousLinearMap_apply hD, fourierInv_eq_fourier_neg]
  apply congrArg (fun g : Euclidean.Space d → ℂ => 𝓕 g (-z))
  funext x
  simp only [D, L, fourierSMulRight_apply, innerSL_apply_apply ℝ, inner_neg_right,
    inner_smul_right, real_inner_comm x a, smul_eq_mul, Complex.real_smul, Complex.ofReal_neg,
    Complex.ofReal_mul]
  push_cast
  ring

#print axioms directional_derivative_fourierInv


open scoped SchwartzMap ContDiff

/-- On L¹ ∩ L², the pointwise inverse Fourier integral represents the
same L² class as the unitary inverse. -/
theorem fourierInv_ae_eq_L2_of_integrable {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (Euclidean.Space d))) (hf : Integrable (f : Euclidean.Space d → ℂ)) :
    𝓕⁻ (f : Euclidean.Space d → ℂ) =ᵐ[volume]
      ((𝓕⁻ f : Lp ℂ 2 (volume : Measure (Euclidean.Space d))) : Euclidean.Space d → ℂ) := by
  let L : Euclidean.Space d →ₗ[ℝ] Euclidean.Space d →ₗ[ℝ] ℝ := -innerₗ (Euclidean.Space d)
  have hc : Continuous (fun p : Euclidean.Space d × Euclidean.Space d => L p.1 p.2) := by
    change Continuous (fun p : Euclidean.Space d × Euclidean.Space d => -(inner ℝ p.1 p.2))
    fun_prop
  have hcont : Continuous (𝓕⁻ (f : Euclidean.Space d → ℂ)) :=
    fourierIntegral_continuous continuous_fourierChar hc hf
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp (𝓕⁻ f)).locallyIntegrable (by norm_num))
  intro g hgs hgc
  let G : 𝓢(Euclidean.Space d, ℂ) :=
    (hgc.comp_left (show Complex.ofRealCLM 0 = 0 from map_zero _)).toSchwartzMap
      (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) from Complex.ofRealCLM.contDiff.comp hgs)
  have hsym (x : Euclidean.Space d) :
      fourierIntegral 𝐞 volume L.flip (G : Euclidean.Space d → ℂ) x =
        𝓕⁻ (G : Euclidean.Space d → ℂ) x := by
    unfold VectorFourier.fourierIntegral
    rw [fourierInv_eq]
    apply integral_congr_ae
    filter_upwards with y
    change 𝐞 (-(-inner ℝ x y)) • G y = 𝐞 (inner ℝ y x) • G y
    rw [neg_neg, real_inner_comm]
  have hpair := integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) continuous_fourierChar hc hf (G.integrable (μ := volume))
  change (∫ x, (𝓕⁻ (f : Euclidean.Space d → ℂ) x) * G x) =
    ∫ x, f x * fourierIntegral 𝐞 volume L.flip (G : Euclidean.Space d → ℂ) x at hpair
  simp_rw [hsym] at hpair
  have hdist := congrArg (fun T : 𝓢'(Euclidean.Space d, ℂ) => T G)
    (Lp.fourierInv_toTemperedDistribution_eq f)
  change (𝓕⁻ (f : 𝓢'(Euclidean.Space d, ℂ))) G =
    Lp.toTemperedDistribution (𝓕⁻ f : Lp ℂ 2 (volume : Measure (Euclidean.Space d))) G at hdist
  rw [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at hdist
  simp only [SchwartzMap.fourierInv_coe, smul_eq_mul] at hdist
  change (∫ x, G x * 𝓕⁻ (f : Euclidean.Space d → ℂ) x) =
    ∫ x, G x * (𝓕⁻ f : Lp ℂ 2 _) x
  simpa only [mul_comm] using hpair.trans (by simpa only [mul_comm] using hdist)

#print axioms fourierInv_ae_eq_L2_of_integrable


private theorem continuous_fourierInv_of_integrable {d : ℕ} {f : Euclidean.Space d → ℂ}
    (hf : Integrable f) : Continuous (𝓕⁻ f) := by
  let L : Euclidean.Space d →ₗ[ℝ] Euclidean.Space d →ₗ[ℝ] ℝ := -innerₗ (Euclidean.Space d)
  have hc : Continuous (fun p : Euclidean.Space d × Euclidean.Space d => L p.1 p.2) := by
    change Continuous (fun p : Euclidean.Space d × Euclidean.Space d => -(inner ℝ p.1 p.2))
    fun_prop
  exact fourierIntegral_continuous continuous_fourierChar hc hf

/-- An integrable L² spectrum has a pointwise inverse in L². -/
theorem memLp_fourierInv_of_integrable {d : ℕ} {f : Euclidean.Space d → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2 volume) : MemLp (𝓕⁻ f) 2 volume := by
  let F := hf₂.toLp f
  have he : (F : Euclidean.Space d → ℂ) =ᵐ[volume] f := hf₂.coeFn_toLp
  have hFin : Integrable (F : Euclidean.Space d → ℂ) := hf.congr he.symm
  have hEq : 𝓕⁻ f = 𝓕⁻ (F : Euclidean.Space d → ℂ) := by
    funext x
    rw [fourierInv_eq_fourier_neg, fourierInv_eq_fourier_neg]
    exact fourier_congr_ae he.symm (-x)
  rw [hEq]
  exact (Lp.memLp (𝓕⁻ F)).ae_eq (fourierInv_ae_eq_L2_of_integrable F hFin).symm

/-- The inverse Fourier integral of the native L² transform recovers
each continuous velocity component pointwise. -/
theorem vectorComponent_eq_fourierInv {d : ℕ} (v : Euclidean.Field d)
    (hv : Euclidean.FiniteSlice v) (hc : Continuous v) (i : Fin d)
    (h : ∀ m : ℕ, Euclidean.fieldMoment m v < ⊤) :
    Euclidean.vectorComponent v i =
      𝓕⁻ ((Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ)
        ((hv i).toLp (Euclidean.vectorComponent v i)) : Euclidean.Space d → ℂ) := by
  let L := (hv i).toLp (Euclidean.vectorComponent v i)
  let F := (Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ) L
  have hd : (d : ℝ) < 4 * ((d + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have hF : Integrable (F : Euclidean.Space d → ℂ) := by
    simpa [F, L] using
      integrable_directional_fourier_symbols_of_fieldMoments hd v hv i [] (by simp) (h _) (h _)
  have he : (𝓕⁻ F : Lp ℂ 2 (volume : Measure (Euclidean.Space d))) = L :=
    (Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ).symm_apply_apply L
  have ha := fourierInv_ae_eq_L2_of_integrable F hF
  rw [he] at ha
  have hvc : Continuous (Euclidean.vectorComponent v i) :=
    Complex.continuous_ofReal.comp
      ((PiLp.proj 2 (fun _ : Fin d => ℝ) i : Euclidean.Space d →L[ℝ] ℝ).continuous.comp hc)
  exact (Measure.eq_of_ae_eq (ha.trans (hv i).coeFn_toLp)
    (continuous_fourierInv_of_integrable hF) hvc).symm

#print axioms memLp_fourierInv_of_integrable
#print axioms vectorComponent_eq_fourierInv


/-- Iterate constant-direction differentiation in the order of the list. -/
noncomputable def directionalDerivatives {d : ℕ} (dirs : List (Euclidean.Space d))
    (f : Euclidean.Space d → ℂ) : Euclidean.Space d → ℂ :=
  match dirs with
  | [] => f
  | a :: rest => fun x => fderiv ℝ (directionalDerivatives rest f) x a

/-- Repeated differentiation of the inverse Fourier integral multiplies
by the product of the corresponding angular symbols. -/
theorem directionalDerivatives_fourierInv {d : ℕ} (f : Euclidean.Space d → ℂ)
    (dirs : List (Euclidean.Space d)) (hdirs : ∀ a ∈ dirs, ‖a‖ ≤ 1)
    (h : ∀ ds : List (Euclidean.Space d), (∀ a ∈ ds, ‖a‖ ≤ 1) →
      let g (x : Euclidean.Space d) :=
        (ds.map (fun a => (inner ℝ a ((2 * Real.pi) • x) : ℂ) * Complex.I)).prod * f x
      Integrable g ∧ Integrable (fun x => ‖x‖ * ‖g x‖)) :
    directionalDerivatives dirs (𝓕⁻ f) =
      𝓕⁻ (fun x => (dirs.map (fun a => (inner ℝ a ((2 * Real.pi) • x) : ℂ) * Complex.I)).prod *
        f x) := by
  induction dirs with
  | nil => simp [directionalDerivatives]
  | cons a rest ih =>
    have hr : ∀ b ∈ rest, ‖b‖ ≤ 1 := fun b hb => hdirs b (List.mem_cons_of_mem _ hb)
    simp only [directionalDerivatives, ih hr, List.map_cons, List.prod_cons]
    funext x
    rw [directional_derivative_fourierInv _ (h rest hr).1 (h rest hr).2]
    apply congrArg (fun g : Euclidean.Space d → ℂ => 𝓕⁻ g x)
    funext y
    simp only [mul_assoc]

#print axioms directionalDerivatives_fourierInv


/-- Reconstruct each classical directional derivative from its native Fourier multiplier. -/
theorem directionalDerivatives_eq_fourierInv_of_fieldMoments {d : ℕ} (v : Euclidean.Field d)
    (hv : Euclidean.FiniteSlice v) (hc : Continuous v) (i : Fin d)
    (h : ∀ m : ℕ, Euclidean.fieldMoment m v < ⊤)
    (dirs : List (Euclidean.Space d)) (hdirs : ∀ a ∈ dirs, ‖a‖ ≤ 1) :
    directionalDerivatives dirs (Euclidean.vectorComponent v i) =
      𝓕⁻ (fun x : Euclidean.Space d =>
        (dirs.map (fun a => (inner ℝ a ((2 * Real.pi) • x) : ℂ) * Complex.I)).prod *
          (Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ)
            ((hv i).toLp (Euclidean.vectorComponent v i)) x) := by
  let F := (Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ)
    ((hv i).toLp (Euclidean.vectorComponent v i))
  let g (ds : List (Euclidean.Space d)) (x : Euclidean.Space d) :=
    (ds.map (fun a => (inner ℝ a ((2 * Real.pi) • x) : ℂ) * Complex.I)).prod * F x
  have hd : (d : ℝ) < 4 * ((d + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have h₂ (ds : List (Euclidean.Space d)) (hs : ∀ a ∈ ds, ‖a‖ ≤ 1) :
      MemLp (g ds) 2 volume :=
    memLp_directional_fourier_symbols_of_fieldMoment v hv i ds hs (h _)
  have hlo (ds : List (Euclidean.Space d)) (hs : ∀ a ∈ ds, ‖a‖ ≤ 1) :
      Integrable (g ds) :=
    integrable_directional_fourier_symbols_of_fieldMoments hd v hv i ds hs (h _) (h _)
  have hhi (ds : List (Euclidean.Space d)) (hs : ∀ a ∈ ds, ‖a‖ ≤ 1) :
      Integrable (fun x => ‖x‖ * ‖g ds x‖) := by
    have hm : Integrable (fun x : Euclidean.Space d => ‖x‖ • g ds x) := by
      apply integrable_of_native_radial_majorant (k := ds.length + 1) hd v hv i _
        (continuous_norm.aestronglyMeasurable.smul (h₂ ds hs).aestronglyMeasurable) _ (h _) (h _)
      intro x
      let r : ℝ := ‖(2 * Real.pi) • x‖
      have hr : ‖x‖ ≤ r := by
        dsimp [r]
        rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
        exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])
      have hgd : ‖g ds x‖ ≤ r ^ ds.length * ‖F x‖ := by
        dsimp [g]
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (directional_fourier_symbols_le_radial ds hs x)
          (norm_nonneg _)
      change ‖‖x‖ • g ds x‖ ≤ r ^ (ds.length + 1) * ‖F x‖
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), pow_succ', mul_assoc]
      exact mul_le_mul hr hgd (norm_nonneg _) (norm_nonneg _)
    simpa only [norm_smul, Real.norm_of_nonneg (norm_nonneg _)] using hm.norm
  calc
    _ = directionalDerivatives dirs (𝓕⁻ (F : Euclidean.Space d → ℂ)) :=
      congrArg (directionalDerivatives dirs) (vectorComponent_eq_fourierInv v hv hc i h)
    _ = _ := directionalDerivatives_fourierInv _ dirs hdirs (fun ds hs => ⟨hlo ds hs, hhi ds hs⟩)

/-- Finite native moments control classical directional derivatives in
both L² and L∞, including the undifferentiated component. -/
theorem directionalDerivatives_memLp_of_fieldMoments {d : ℕ} (v : Euclidean.Field d)
    (hv : Euclidean.FiniteSlice v) (hc : Continuous v) (i : Fin d)
    (h : ∀ m : ℕ, Euclidean.fieldMoment m v < ⊤)
    (dirs : List (Euclidean.Space d)) (hdirs : ∀ a ∈ dirs, ‖a‖ ≤ 1) :
    MemLp (directionalDerivatives dirs (Euclidean.vectorComponent v i)) 2 volume ∧
    MemLp (directionalDerivatives dirs (Euclidean.vectorComponent v i)) ⊤ volume := by
  let F := (Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ)
    ((hv i).toLp (Euclidean.vectorComponent v i))
  let g (x : Euclidean.Space d) :=
    (dirs.map (fun a => (inner ℝ a ((2 * Real.pi) • x) : ℂ) * Complex.I)).prod * F x
  have hd : (d : ℝ) < 4 * ((d + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have h₁ : Integrable g :=
    integrable_directional_fourier_symbols_of_fieldMoments hd v hv i dirs hdirs (h _) (h _)
  have h₂ : MemLp g 2 volume :=
    memLp_directional_fourier_symbols_of_fieldMoment v hv i dirs hdirs (h _)
  rw [directionalDerivatives_eq_fourierInv_of_fieldMoments v hv hc i h dirs hdirs]
  change MemLp (𝓕⁻ g) 2 volume ∧ MemLp (𝓕⁻ g) ⊤ volume
  refine ⟨memLp_fourierInv_of_integrable h₁ h₂, ?_⟩
  apply memLp_top_of_bound (continuous_fourierInv_of_integrable h₁).aestronglyMeasurable
    (∫ x, ‖g x‖)
  filter_upwards with x
  rw [fourierInv_eq]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp)

#print axioms directionalDerivatives_memLp_of_fieldMoments


private theorem eLpNorm_fourierInv_eq {d : ℕ} {f : Euclidean.Space d → ℂ}
    (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    eLpNorm (𝓕⁻ f) 2 volume = eLpNorm f 2 volume := by
  let F := h₂.toLp f
  let G : Lp ℂ 2 (volume : Measure (Euclidean.Space d)) := 𝓕⁻ F
  have he : (F : Euclidean.Space d → ℂ) =ᵐ[volume] f := h₂.coeFn_toLp
  have hFin : Integrable (F : Euclidean.Space d → ℂ) := h₁.congr he.symm
  have hEq : 𝓕⁻ f = 𝓕⁻ (F : Euclidean.Space d → ℂ) := by
    funext x
    rw [fourierInv_eq_fourier_neg, fourierInv_eq_fourier_neg]
    exact fourier_congr_ae he.symm (-x)
  rw [hEq, eLpNorm_congr_ae (fourierInv_ae_eq_L2_of_integrable F hFin), ← eLpNorm_congr_ae he]
  apply (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top G) (Lp.eLpNorm_ne_top F)).mp
  change ‖G‖ = ‖F‖
  exact ((Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ).symm.norm_map F)

/-- The squared L² seminorm of any iterated unit directional derivative
is bounded by the native even moment of the corresponding order. -/
theorem directionalDerivatives_eLpNorm_sq_le_fieldMoment {d : ℕ} (v : Euclidean.Field d)
    (hv : Euclidean.FiniteSlice v) (hc : Continuous v) (i : Fin d)
    (h : ∀ m : ℕ, Euclidean.fieldMoment m v < ⊤)
    (dirs : List (Euclidean.Space d)) (hdirs : ∀ a ∈ dirs, ‖a‖ ≤ 1) :
    (eLpNorm (directionalDerivatives dirs (Euclidean.vectorComponent v i)) 2 volume) ^ 2 ≤
      Euclidean.fieldMoment (2 * dirs.length) v := by
  let F := (Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ)
    ((hv i).toLp (Euclidean.vectorComponent v i))
  let g (x : Euclidean.Space d) :=
    (dirs.map (fun a => (inner ℝ a ((2 * Real.pi) • x) : ℂ) * Complex.I)).prod * F x
  have hd : (d : ℝ) < 4 * ((d + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have h₁ : Integrable g :=
    integrable_directional_fourier_symbols_of_fieldMoments hd v hv i dirs hdirs (h _) (h _)
  have h₂ : MemLp g 2 volume :=
    memLp_directional_fourier_symbols_of_fieldMoment v hv i dirs hdirs (h _)
  rw [directionalDerivatives_eq_fourierInv_of_fieldMoments v hv hc i h dirs hdirs]
  change (eLpNorm (𝓕⁻ g) 2 volume) ^ 2 ≤ _
  rw [eLpNorm_fourierInv_eq h₁ h₂]
  apply le_trans _ (weighted_fourier_le_fieldMoment v hv i (k := dirs.length))
  apply pow_le_pow_left'
  apply eLpNorm_mono
  intro x
  change ‖g x‖ ≤ ‖(‖(2 * Real.pi) • x‖ ^ dirs.length) • F x‖
  unfold g
  rw [norm_mul, norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact mul_le_mul_of_nonneg_right (directional_fourier_symbols_le_radial dirs hdirs x)
    (norm_nonneg _)

#print axioms directionalDerivatives_eLpNorm_sq_le_fieldMoment

 /-- Quantitative Cauchy–Schwarz for the inverse Bessel weight. -/
theorem eLpNorm_one_le_bessel_weighted_L2 {d : ℕ} {s : ℝ} (hd : (d : ℝ) < 4 * s)
    (g : Euclidean.Space d → ℂ)
    (hg : MemLp (fun x : Euclidean.Space d => ((1 + ‖x‖ ^ 2) ^ s : ℝ) • g x) 2 volume) :
    eLpNorm g 1 volume ≤
      eLpNorm (fun x : Euclidean.Space d => (1 + ‖x‖ ^ 2 : ℝ) ^ (-s)) 2 volume *
      eLpNorm (fun x : Euclidean.Space d => ((1 + ‖x‖ ^ 2) ^ s : ℝ) • g x) 2 volume := by
  let invWeight (x : Euclidean.Space d) : ℝ := (1 + ‖x‖ ^ 2) ^ (-s)
  let weighted (x : Euclidean.Space d) := ((1 + ‖x‖ ^ 2) ^ s : ℝ) • g x
  have he : g = invWeight • weighted := by
    funext x
    change g x = invWeight x • (((1 + ‖x‖ ^ 2) ^ s : ℝ) • g x)
    rw [smul_smul]
    unfold invWeight
    rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, one_smul]
  conv_lhs => rw [he]
  exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    hg.aestronglyMeasurable (memLp_inverse_bessel_weight hd).aestronglyMeasurable

#print axioms eLpNorm_one_le_bessel_weighted_L2


/-- On the plane, the zeroth and fourth moments bound the pointwise
velocity component through the L¹ norm of its Fourier transform. -/
theorem planar_vectorComponent_pointwise_bound {v : Euclidean.Field 2}
    (hv : Euclidean.FiniteSlice v) (hc : Continuous v) (i : Fin 2)
    (h : ∀ m : ℕ, Euclidean.fieldMoment m v < ⊤) (x : Euclidean.Space 2) :
    ENNReal.ofReal ‖Euclidean.vectorComponent v i x‖ ≤
      eLpNorm (fun z : Euclidean.Space 2 => (1 + ‖z‖ ^ 2 : ℝ) ^ (-(1 : ℝ))) 2 volume *
        ((Euclidean.fieldMoment 0 v) ^ (1 / 2 : ℝ) +
          (Euclidean.fieldMoment 4 v) ^ (1 / 2 : ℝ)) := by
  let F := (Lp.fourierTransformₗᵢ (Euclidean.Space 2) ℂ)
    ((hv i).toLp (Euclidean.vectorComponent v i))
  let G (z : Euclidean.Space 2) := (‖(2 * Real.pi) • z‖ ^ 2) • F z
  let W (z : Euclidean.Space 2) := ((1 + ‖z‖ ^ 2 : ℝ) ^ (1 : ℝ)) • F z
  have hg : MemLp G 2 volume := memLp_weighted_fourier_of_fieldMoment (k := 2) v hv i (h 4)
  have fL : MemLp (F : Euclidean.Space 2 → ℂ) 2 volume := Lp.memLp F
  have hwc : Continuous (fun z : Euclidean.Space 2 => (1 + ‖z‖ ^ 2 : ℝ) ^ (1 : ℝ)) := by
    simp only [Real.rpow_one]
    exact continuous_const.add (continuous_norm.pow 2)
  have hmin (z : Euclidean.Space 2) : ‖z‖ ≤ ‖(2 * Real.pi) • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])
  have hpoint (z : Euclidean.Space 2) : ‖W z‖ ≤ ‖F z‖ + ‖G z‖ := by
    unfold W G
    rw [Real.rpow_one, norm_smul (1 + ‖z‖ ^ 2 : ℝ), norm_smul (‖(2 * Real.pi) • z‖ ^ 2),
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖z‖ ^ 2),
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), add_mul, one_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg z) (hmin z) 2) (norm_nonneg (F z))) _
  have hw : MemLp W 2 volume :=
    (fL.norm.add hg.norm).of_le (hwc.aestronglyMeasurable.smul fL.aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun z => by
        change ‖W z‖ ≤ ‖‖F z‖ + ‖G z‖‖
        simpa only [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using hpoint z))
  have hf₁ : Integrable (F : Euclidean.Space 2 → ℂ) :=
    integrable_of_bessel_weighted_L2 (s := 1) (by norm_num) _ hw
  have hW : eLpNorm W 2 volume ≤ eLpNorm F 2 volume + eLpNorm G 2 volume := by
    calc
      _ ≤ eLpNorm (fun z => ‖F z‖ + ‖G z‖) 2 volume :=
        eLpNorm_mono (fun z => by
          simpa only [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using hpoint z)
      _ ≤ _ := by
        change eLpNorm ((fun z => ‖F z‖) + (fun z => ‖G z‖)) 2 volume ≤ _
        simpa only [eLpNorm_norm] using eLpNorm_add_le
          fL.aestronglyMeasurable.norm hg.aestronglyMeasurable.norm (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have root (A B : ℝ≥0∞) (hab : A ^ 2 ≤ B) : A ≤ B ^ (1 / 2 : ℝ) := by
    have hh := ENNReal.rpow_le_rpow hab (by norm_num : 0 ≤ (1 / 2 : ℝ))
    rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show (↑(2 : ℕ) * (1 / 2 : ℝ)) = 1 by norm_num,
      ENNReal.rpow_one] at hh
  have h0 : eLpNorm F 2 volume ≤ (Euclidean.fieldMoment 0 v) ^ (1 / 2 : ℝ) := by
    apply root
    simpa using weighted_fourier_le_fieldMoment (k := 0) v hv i
  have h4 : eLpNorm G 2 volume ≤ (Euclidean.fieldMoment 4 v) ^ (1 / 2 : ℝ) :=
    root _ _ (weighted_fourier_le_fieldMoment (k := 2) v hv i)
  have hnorm : ‖𝓕⁻ (F : Euclidean.Space 2 → ℂ) x‖ ≤ ∫ z, ‖F z‖ := by
    rw [fourierInv_eq]
    exact (norm_integral_le_integral_norm _).trans_eq (by simp)
  have hp := ENNReal.ofReal_le_ofReal hnorm
  rw [ofReal_integral_norm_eq_lintegral_enorm hf₁, ← eLpNorm_one_eq_lintegral_enorm] at hp
  rw [congrFun (vectorComponent_eq_fourierInv v hv hc i h) x]
  exact hp.trans ((eLpNorm_one_le_bessel_weighted_L2 (s := 1) (by norm_num) _ hw).trans
    (mul_le_mul_right (hW.trans (add_le_add h0 h4)) _))

#print axioms planar_vectorComponent_pointwise_bound

end D1Transfer
