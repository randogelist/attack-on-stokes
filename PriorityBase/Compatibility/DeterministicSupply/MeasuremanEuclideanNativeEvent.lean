import MeasuremanEuclideanWeakBounds

open MeasureTheory Set Filter FourierTransform Topology
open scoped ENNReal NNReal Laplacian Topology

namespace Measureman

open ModifiedNSE.Euclidean

private abbrev Coord {d : ℕ} (v : Field d) (i : Fin d) : Space d → ℝ := fun x => v x i
private abbrev CoordL2 {d : ℕ} (v : Field d) := ∀ i, MemLp (Coord v i) 2 volume

private theorem finite_iff_coord {d : ℕ} (v : Field d) : FiniteSlice v ↔ CoordL2 v :=
  ⟨fun h i => Complex.reCLM.comp_memLp' (h i), fun h i => Complex.ofRealCLM.comp_memLp' (h i)⟩

private noncomputable def coordMoment {d : ℕ} (v : Field d) (h : CoordL2 v) (i : Fin d) (m : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖x‖^m) * ENNReal.ofReal (‖realSliceFourier ((h i).toLp (Coord v i)) x‖^2)

private theorem fieldMoment_sum {d : ℕ} (v : Field d) (h : CoordL2 v) (m : ℕ) :
    fieldMoment m v = ENNReal.ofReal ((2*Real.pi)^m) * ∑ i, coordMoment v h i m := by
  let f (x : Space d) := WithLp.toLp 2 (fun i => realSliceFourier ((h i).toLp (Coord v i)) x : Fin d → ℂ)
  have hc := (finite_iff_coord v).mpr h
  have hh (i : Fin d) : (hc i).toLp (vectorComponent v i) =
      Complex.ofRealCLM.compLpL 2 volume ((h i).toLp (Coord v i)) := by
    apply Lp.ext
    filter_upwards [(hc i).coeFn_toLp, Complex.ofRealCLM.coeFn_compLpL ((h i).toLp (Coord v i)), (h i).coeFn_toLp]
      with x ha hb hx
    rw [ha,hb,hx]
    rfl
  have ha : ∀ᵐ x ∂volume, ∀ i : Fin d, (Lp.fourierTransformₗᵢ (Space d) ℂ ((hc i).toLp (vectorComponent v i))) x = f x i := by
    filter_upwards with x i
    rw [hh]
    rfl
  rw [native_fieldMoment_eq_of_component_spectra hc ha]
  congr 1
  simp only [EuclideanSpace.norm_sq_eq (f _), ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), Finset.mul_sum]
  apply lintegral_finsetSum'
  intro i _
  exact ((by fun_prop : Measurable (fun x : Space d => ENNReal.ofReal (‖x‖^m))).mul
    (by change Measurable (fun x => ENNReal.ofReal (‖realSliceFourier ((h i).toLp (Coord v i)) x‖^2)); fun_prop)).aemeasurable

private theorem physical_energy_sum {d : ℕ} (v : Field d) (h : CoordL2 v) :
    (∫⁻ x, ENNReal.ofReal (‖v x‖^2)) = ∑ i, ENNReal.ofReal (‖(h i).toLp (Coord v i)‖^2) := by
  have H (i : Fin d) : (∫⁻ x, ENNReal.ofReal (‖Coord v i x‖^2)) =
      ENNReal.ofReal (‖(h i).toLp (Coord v i)‖^2) := by
    have H := weighted_energy_eq_state_norm ((h i).toLp (Coord v i)) (w := fun _ => 1)
      (by intro x; norm_num) (f := Coord v i) (by simpa only [inv_one,one_smul] using (h i).coeFn_toLp)
    simpa only [ENNReal.ofReal_one,one_mul,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using H
  simp_rw [EuclideanSpace.norm_sq_eq (v _),ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),← H]
  apply lintegral_finsetSum'
  intro i _
  exact ENNReal.continuous_ofReal.aemeasurable.comp_aemeasurable ((h i).aestronglyMeasurable.norm.aemeasurable.pow_const 2)

private def CoordBound {d : ℕ} (v : Field d) (m A B : ℕ) : Prop :=
  ∀ i, ∃ h : MemLp (Coord v i) 2 volume, ‖h.toLp (Coord v i)‖ ≤ (A : ℝ) ∧
    (∫⁻ x, ENNReal.ofReal (‖x‖^m) * ENNReal.ofReal (‖realSliceFourier (h.toLp (Coord v i)) x‖^2)) ≤
      ENNReal.ofReal ((B:ℝ)^2)

private def WindowBounds {d : ℕ} (v : Velocity d) (A : ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (m N : ℕ) (t : ℝ), t ∈ Icc 0 (N:ℝ) → CoordBound (v t) m A (B m N)

private def NativeBounds {d : ℕ} (v : Velocity d) : Prop :=
  (∀ t ≥ 0, FiniteSlice (v t)) ∧
  (∀ m : ℕ, ModifiedNSE.Physical.CompactWindowBounds (fun t => fieldMoment m (v t)) ⊤) ∧
  ∃ E : ℝ≥0, ∀ t ≥ 0, (∫⁻ x, ENNReal.ofReal (‖v t x‖^2)) ≤ (E : ℝ≥0∞)

private theorem exists_nat_sq_bound (E : ℝ≥0∞) (hE : E < ⊤) :
    ∃ B : ℕ, E ≤ ENNReal.ofReal ((B:ℝ)^2) := by
  obtain ⟨B,hB⟩ := exists_nat_ge (max E.toReal 1)
  have h₁ := (le_max_right E.toReal 1).trans hB
  have h₂ := (le_max_left E.toReal 1).trans hB
  rw [← ENNReal.ofReal_toReal hE.ne]
  exact ⟨B,ENNReal.ofReal_le_ofReal (by nlinarith)⟩

private theorem nativeBounds_iff_windows {d : ℕ} (v : Velocity d) :
    NativeBounds v ↔ ∃ A B, WindowBounds v A B := by
  constructor
  · rintro ⟨hF,hS,E,hE⟩
    obtain ⟨A,hA⟩ := exists_nat_sq_bound E ENNReal.coe_lt_top
    have hwin (m N : ℕ) : ∃ K : ℕ, ∀ t ∈ Icc 0 (N:ℝ), fieldMoment m (v t) ≤ ENNReal.ofReal ((K:ℝ)^2) := by
      obtain ⟨L,hL,hb⟩ := hS m N (Nat.cast_nonneg _) ENNReal.ofReal_lt_top
      obtain ⟨K,hK⟩ := exists_nat_sq_bound L hL
      exact ⟨K,fun t ht => (hb t ht).trans hK⟩
    choose B hB using hwin
    refine ⟨A,B,fun m N t ht i => ?_⟩
    have h := (finite_iff_coord _).mp (hF t ht.1)
    refine ⟨h i,?_,?_⟩
    · have hsum := hE t ht.1
      rw [physical_energy_sum _ h] at hsum
      have hh := (Finset.single_le_sum (f := fun i => ENNReal.ofReal (‖(h i).toLp (Coord (v t) i)‖^2))
        (fun _ _ => zero_le) (Finset.mem_univ i)).trans (hsum.trans hA)
      have hs := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hh
      nlinarith [norm_nonneg ((h i).toLp (Coord (v t) i)), Nat.cast_nonneg (α := ℝ) A]
    · have hb := hB m N t ht
      rw [fieldMoment_sum _ h] at hb
      have hscale : 1 ≤ ENNReal.ofReal ((2*Real.pi)^m) := by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
          (one_le_pow₀ (by linarith [Real.pi_gt_three] : 1 ≤ 2*Real.pi) : 1 ≤ (2*Real.pi)^m)
      exact (Finset.single_le_sum (f := fun i => coordMoment (v t) h i m) (fun _ _ => zero_le)
        (Finset.mem_univ i)).trans ((le_mul_of_one_le_left' hscale).trans hb)
  · rintro ⟨A,B,w⟩
    have hf (t : ℝ) (ht : 0 ≤ t) : CoordL2 (v t) :=
      fun i => (w 0 ⌈t⌉₊ t ⟨ht,Nat.le_ceil t⟩ i).choose
    refine ⟨fun t ht => (finite_iff_coord _).mpr (hf t ht),?_,?_⟩
    · intro m H hH _
      let N := ⌈H⌉₊
      let C := ENNReal.ofReal ((2*Real.pi)^m)
      let K := ENNReal.ofReal (((B m N):ℝ)^2)
      refine ⟨C * (∑ _ : Fin d, K), ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)),?_⟩
      intro t ht
      change fieldMoment m (v t) ≤ _
      rw [fieldMoment_sum _ (hf t ht.1)]
      apply mul_le_mul le_rfl _ zero_le zero_le
      apply Finset.sum_le_sum
      intro i _
      exact (w m N t ⟨ht.1,ht.2.trans (Nat.le_ceil H)⟩ i).choose_spec.2
    · let E : ℝ≥0 := ∑ _ : Fin d, (A:ℝ≥0)^2
      refine ⟨E,fun t ht => ?_⟩
      rw [physical_energy_sum _ (hf t ht)]
      simp only [E,ENNReal.ofNNReal_finsetSum]
      apply Finset.sum_le_sum
      intro i _
      have hh := (w 0 ⌈t⌉₊ t ⟨ht,Nat.le_ceil t⟩ i).choose_spec.1
      simpa only [ENNReal.ofReal_pow (Nat.cast_nonneg (α := ℝ) A), ENNReal.ofReal_natCast, ENNReal.coe_pow, ENNReal.coe_natCast] using ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hh 2)

private abbrev BoundsCode := ℕ × (ℕ → ℕ → ℕ)

private theorem closed_discrete_choice {X I : Type*} [TopologicalSpace X] [TopologicalSpace I]
    [DiscreteTopology I] (c : X → I) (hc : Continuous c) (F : I → Set X) (hF : ∀ i, IsClosed (F i)) :
    IsClosed {x | x ∈ F (c x)} := by
  have he : {x | x ∈ F (c x)} = ⋂ i, c ⁻¹' ({i}ᶜ) ∪ F i := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter,mem_union,mem_preimage,mem_compl_iff,mem_singleton_iff]
    exact ⟨fun h i => by by_cases hi : c x = i; exact Or.inr (hi ▸ h); exact Or.inl hi,
      fun h => (h (c x)).resolve_left (not_not_intro rfl)⟩
  rw [he]
  exact isClosed_iInter fun i => ((isOpen_discrete ({i} : Set I)).isClosed_compl.preimage hc).union (hF i)

private theorem isClosed_windowBounds (d : ℕ) :
    IsClosed {w : C(ℝ × Space d,Space d) × BoundsCode |
      WindowBounds (fun t x => w.1 (t,x)) w.2.1 w.2.2} := by
  unfold WindowBounds CoordBound
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun m => isClosed_iInter fun N => isClosed_iInter fun t =>
    isClosed_iInter fun _ => isClosed_iInter fun i => ?_
  let X := C(ℝ × Space d,Space d) × BoundsCode
  let c (w : X) := (w.2.1,w.2.2 m N)
  have hc : Continuous c := by dsimp [c]; fun_prop
  let u (w : X) (x : Space d) := w.1 (t,x) i
  have hu : Continuous u.uncurry := by dsimp [u,Function.uncurry,X]; fun_prop
  exact closed_discrete_choice c hc _ fun ab => isClosed_L2_spectral_moment u hu m
    (ab.1:ℝ) (ab.2:ℝ) (Nat.cast_nonneg _)

private theorem constrained_iff_native {d : ℕ} (ν : ℝ) (g : solenoidalSchwartz d) :
    ConstrainedEuclideanRegular (fun u (c : BoundsCode) => WindowBounds u c.1 c.2) ν g ↔
      Regular ν (nativeDatum g) := by
  constructor
  · rintro ⟨u,p,c,⟨hi,hu,hp,hd,hm⟩,hc⟩
    obtain ⟨hf,hs,he⟩ := (nativeBounds_iff_windows u).mpr ⟨c.1,c.2,hc⟩
    exact ⟨u,p,native_evolution_of_smooth ν _ u p hi hu hp hd hm hf hs he⟩
  · rintro ⟨u,p,h⟩
    have H : NativeBounds u := ⟨fun t ht => h.finite_slices t ⟨ht,ENNReal.ofReal_lt_top⟩,
      h.sobolev_windows, by
        obtain ⟨B,hB⟩ := h.energy_bound
        exact ⟨B,fun t ht => hB t ⟨ht,ENNReal.ofReal_lt_top⟩⟩⟩
    obtain ⟨A,B,hcode⟩ := (nativeBounds_iff_windows u).mp H
    have hset : {z : ℝ × Space d | Active ⊤ z.1} = Ici 0 ×ˢ univ := by ext z; simp [Active]
    have hu := h.velocity_smooth
    have hp := h.pressure_smooth
    rw [hset] at hu hp
    refine ⟨u,p,(A,B),⟨h.initial,hu,hp,?_,?_⟩,hcode⟩
    · intro t ht x
      simpa only [divergence,spatialDerivative,basis,EuclideanSpace.basisFun_apply] using
        h.solenoidal t ⟨ht,ENNReal.ofReal_lt_top⟩ x
    · intro t ht x i
      have hslice : ContDiff ℝ (⊤ : ℕ∞) (u t) := by
        rw [← contDiffOn_univ]
        exact hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨ht.le,trivial⟩)
      have he := h.equation t ⟨ht.le,ENNReal.ofReal_lt_top⟩ x
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht),native_laplacian_eq _
        (hslice.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) x] at he
      apply eq_sub_iff_add_eq.mpr
      simpa only [ModifiedNSE.Euclidean.gradient,PiLp.add_apply,WithLp.ofLp_toLp,basis,EuclideanSpace.basisFun_apply] using
        congrArg (fun z : Space d => z i) he

/-- Global regularity in the native finite-energy and Sobolev class is
measurable in the completion of every finite law on solenoidal Schwartz data. -/
theorem native_regular_nullMeasurableSet {d : ℕ} (ν : ℝ) :
    letI := borel (solenoidalSchwartz d)
    ∀ (μ : Measure (solenoidalSchwartz d)) [IsFiniteMeasure μ],
      NullMeasurableSet {g | Regular ν (nativeDatum g)} μ := by
  let test := fun (u : Velocity d) (c : BoundsCode) => WindowBounds u c.1 c.2
  have respect : ∀ u v k, (∀ t ≥ 0, ∀ x, u t x = v t x) → (test u k ↔ test v k) := by
    intro u v k h
    constructor
    · intro H m N t ht
      rw [← funext (h t ht.1)]
      exact H m N t ht
    · intro H m N t ht
      rw [funext (h t ht.1)]
      exact H m N t ht
  have h := constrainedEuclideanRegular_nullMeasurableSet ν test respect (isClosed_windowBounds d)
  simpa only [test,constrained_iff_native] using h

/-- Native regularity and both strict size bounds form a measurable event
under every completed finite Borel law. -/
theorem native_large_data_nullMeasurableSet {d : ℕ} (ν R : ℝ) :
    letI := borel (solenoidalSchwartz d)
    ∀ (μ : Measure (solenoidalSchwartz d)) [IsFiniteMeasure μ],
      NullMeasurableSet (nativeRegularLargeData d ν R) μ := by
  let _ := borel (solenoidalSchwartz d)
  let _ : BorelSpace (solenoidalSchwartz d) := ⟨rfl⟩
  intro μ hμ
  let V := Space d
  let I := SchwartzMap.postcompCLM (E := V) (complexifyVelocity d)
  have hc : Continuous (fun g : solenoidalSchwartz d => I g.val) := I.continuous.comp continuous_subtype_val
  apply (native_regular_nullMeasurableSet ν μ).inter
  exact ((isOpen_lt continuous_const ((((SchwartzMap.toLpCLM ℝ V 2 volume).continuous.comp continuous_subtype_val).norm).pow 2)).inter
    (isOpen_lt continuous_const ((continuous_homogeneous_fourier_norm (d-2)).comp hc))).measurableSet.nullMeasurableSet

/-- The Euclidean Measureman bridge on the real divergence-free Schwartz
space, using the repository's ordinary unforced global regularity predicate. -/
theorem measureman_euclid {d : ℕ} (hd : 1 < d) :
    letI := borel (solenoidalSchwartz d)
    ∃ S : (ℕ → ℝ) → solenoidalSchwartz d, Measurable S ∧ CenteredFullSupportGaussian (standardCoordinateLaw.map S) ∧
      ∀ ν > 0, ∃ (s : ℝ → Finset ℕ) (r : ℝ → ℕ → ℝ),
        (∀ R j, 0 < r R j) ∧ (∀ R j, j ∉ s R → r R j = 1) ∧
        let μ (R : ℝ) := standardCoordinateLaw.map (fun ω => S (fun j => r R j * ω j))
        (∀ R, CenteredFullSupportGaussian (μ R) ∧ μ R ≪ standardCoordinateLaw.map S ∧
          standardCoordinateLaw.map S ≪ μ R ∧ NullMeasurableSet (nativeRegularLargeData d ν R) (μ R)) ∧
        Tendsto (fun R => μ R (nativeRegularLargeData d ν R)) atTop (𝓝 1) := by
  let _ := borel (solenoidalSchwartz d)
  obtain ⟨S,hm,hγ,H⟩ := native_euclidean_gaussian_family hd
  refine ⟨S,hm,hγ,fun ν hν => ?_⟩
  obtain ⟨s,r,hpos,hone,hg,_,hlim⟩ := H ν hν
  refine ⟨s,r,hpos,hone,fun R => ?_,hlim⟩
  obtain ⟨h,hac,hca⟩ := hg R
  let _ := h.gaussian.toIsProbabilityMeasure
  exact ⟨h,hac,hca,native_large_data_nullMeasurableSet ν R _⟩

end Measureman

#print axioms Measureman.native_regular_nullMeasurableSet
#print axioms Measureman.measureman_euclid
