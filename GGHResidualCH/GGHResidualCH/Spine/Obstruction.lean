import GGHResidualCH.Spine.Construction

/-! A descriptive-set obstruction in the topology of pointwise observations.
We work with continuous parametrizations and never impose measurability on Γ. -/
noncomputable section
namespace GGHResidualCH
open Set TopologicalSpace MeasureTheory
set_option autoImplicit false

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Every nonempty open set in the parameter space must represent at least
two histories. The countable set of test pairs is independent of time. -/
theorem bx11_times {K : Type} [TopologicalSpace K] [SecondCountableTopology K]
    [Nonempty K] [BaireSpace K] (F : K → ℝ → Z)
    (hc : ∀ t ∈ unitTimes, Continuous (fun x => F x t))
    (hpair : ∀ U : Set K, IsOpen U → U.Nonempty → ∃ x ∈ U, ∃ y ∈ U, F x ≠ F y)
    (hco : ∀ x y, F x ≠ F y → {t | t ∈ unitTimes ∧ F x t = F y t}.Countable) :
    {t | t ∈ unitTimes ∧ (range (fun x => F x t)).Countable}.Countable := by
  classical
  obtain ⟨B, hb, hempty, hB⟩ := TopologicalSpace.exists_countable_basis K
  letI : Countable B := hb.to_subtype
  have pick (b : B) : ∃ x ∈ b.val, ∃ y ∈ b.val, F x ≠ F y := by
    refine hpair b.val (hB.isOpen b.property) (nonempty_iff_ne_empty.mpr ?_)
    intro e
    have hb' := b.property
    rw [e] at hb'
    exact hempty hb'
  choose x hx hx' using pick
  choose y hy hne using hx'
  apply (countable_iUnion (fun b : B => hco (x b) (y b) (hne b))).mono
  rintro t ⟨ht, ht'⟩
  let V := range (fun z => F z t)
  letI : Countable V := ht'.to_subtype
  let A : V → Set K := fun v => {z | F z t = v.val}
  have closed (v : V) : IsClosed (A v) := isClosed_eq (hc t ht) continuous_const
  have cover : ⋃ v, A v = univ := by
    apply Set.eq_univ_of_forall
    intro z
    exact mem_iUnion.mpr ⟨⟨F z t, z, rfl⟩, rfl⟩
  obtain ⟨v, z, hz⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  obtain ⟨U, hU, _, sub⟩ := hB.exists_subset_of_mem_open hz isOpen_interior
  let b : B := ⟨U, hU⟩
  have he (w : K) (hw : w ∈ U) : F w t = v.val := by
    change w ∈ A v
    exact interior_subset (sub hw)
  exact mem_iUnion.mpr ⟨b, ht, (he _ (hx b)).trans (he _ (hy b)).symm⟩

/-- Prune the open sets with countable image. The remaining closed Polish
subspace has no nonempty relatively open set of constant image. -/
private theorem prune {X Y : Type} [TopologicalSpace X] [PolishSpace X]
    (F : X → Y) (hu : ¬ (range F).Countable) :
    ∃ K : Set X, IsClosed K ∧ K.Nonempty ∧
      ∀ U : Set K, IsOpen U → U.Nonempty → ∃ x ∈ U, ∃ y ∈ U, F x.val ≠ F y.val := by
  classical
  obtain ⟨B, hb, _, hB⟩ := TopologicalSpace.exists_countable_basis X
  let D := {U ∈ B | (F '' U).Countable}
  have hd : D.Countable := hb.mono (fun _ h => h.1)
  let V := ⋃ U ∈ D, U
  have ho : IsOpen V := isOpen_biUnion fun _ h => hB.isOpen h.1
  have hv : (F '' V).Countable := by
    apply (hd.biUnion (fun U h => (show (F '' U).Countable from h.2))).mono
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨U, hU, x, hxU, rfl⟩
  have hn : Vᶜ.Nonempty := by
    by_contra h
    apply hu
    apply hv.mono
    rintro _ ⟨x, rfl⟩
    exact ⟨x, Classical.byContradiction fun hx => h ⟨x, hx⟩, rfl⟩
  let K : Set X := Vᶜ
  refine ⟨K, ho.isClosed_compl, hn, ?_⟩
  intro U hopen hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨O, ho', he⟩ := isOpen_induced_iff.mp hopen
  have hxO : x.val ∈ O := by
    rw [← he] at hx
    exact hx
  obtain ⟨W, hW, hxW, hw⟩ := hB.exists_subset_of_mem_open hxO ho'
  refine ⟨x, hx, ?_⟩
  by_contra! h
  have hcnt : (F '' W).Countable := by
    apply (hv.insert (F x.val)).mono
    rintro _ ⟨y, hy, rfl⟩
    by_cases hmem : y ∈ V
    · exact Or.inr ⟨y, hmem, rfl⟩
    · let y' : K := ⟨y, hmem⟩
      have hU : y' ∈ U := by
        rw [← he]
        exact hw hy
      exact Or.inl (h y' hU).symm
  exact x.property (mem_iUnion₂.mpr ⟨W, ⟨hW, hcnt⟩, hxW⟩)

/-- BX11. In particular take Y to be a space of continuous histories.
The map read can use any extension off the interval. -/
theorem bx11 {Y : Type} [TopologicalSpace Y] {A : Set Y} (hA : AnalyticSet A)
    (read : Y → ℝ → Z) (hc : ∀ t ∈ unitTimes, Continuous (fun y => read y t))
    (hi : InjOn read A) {P : (ℝ → Z) → Prop} {Γ : Set (ℝ → Z)}
    (hΓ : Family P unitTimes Γ) (hsub : MapsTo read A Γ) : A.Countable := by
  classical
  obtain ⟨X, inst, pol, g, hg, rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp hA
  by_contra hu
  let F : X → ℝ → Z := read ∘ g
  have hr : ¬ (range F).Countable := by
    intro h
    apply hu
    apply countable_of_injective_of_countable_image hi
    apply h.mono
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨K, hK, hn, hp⟩ := prune F hr
  letI : PolishSpace K := hK.polishSpace
  letI : Nonempty K := hn.to_subtype
  have hmem (x : K) : F x.val ∈ Γ := hsub (mem_range_self x.val)
  have he (t : ℝ) (ht : t ∈ unitTimes) : Continuous (fun x : K => F x.val t) :=
    ((hc t ht).comp hg).comp continuous_subtype_val
  have htimes := bx11_times (fun x : K => F x.val) he hp (by
    intro x y hxy
    exact bx01_coincidence (hΓ.analytic _ (hmem x)) (hΓ.analytic _ (hmem y))
      (fun h => hxy (hΓ.separates _ (hmem x) _ (hmem y) h)))
  have ht : unitTimes.Countable := by
    apply htimes.mono
    intro t ht
    refine ⟨ht, (hΓ.counts t ht).mono ?_⟩
    rintro _ ⟨x, rfl⟩
    exact ⟨_, hmem x, rfl⟩
  have hh : (Ioo (0:ℝ) 1).Countable := ht.mono Ioo_subset_Icc_self
  have hle := Cardinal.le_aleph0_iff_set_countable.mpr hh
  rw [Cardinal.mk_Ioo_real (show (0:ℝ) < 1 by norm_num)] at hle
  exact Cardinal.aleph0_lt_aleph_one.not_ge (Cardinal.aleph_one_le_continuum.trans hle)

/-- A measurable parametrization on a standard Borel source has countable
range inside Γ. A pushforward probability on this range is countably supported. -/
theorem bx11_standard {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [SecondCountableTopology Y] {g : X → Y} (hg : Measurable g)
    (read : Y → ℝ → Z) (hc : ∀ t ∈ unitTimes, Continuous (fun y => read y t))
    (hi : InjOn read (range g)) {P : (ℝ → Z) → Prop} {Γ : Set (ℝ → Z)}
    (hΓ : Family P unitTimes Γ) (hsub : MapsTo read (range g) Γ) :
    (range g).Countable := by
  have ha : AnalyticSet (range g) := by
    simpa only [Set.image_univ] using (MeasurableSet.univ.analyticSet_image hg)
  exact bx11 ha read hc hi hΓ hsub

/-- A nonzero Fourier coefficient and one translation direction suffice.
The map x ↦ arctan(x)/k chooses a distinct phase for each real x. -/
theorem bx12_orbit {S : Type} (R D : Set S) (hD : D.Countable)
    (phase : ∀ a ∉ R, ∃ (p : S → ℂ) (k : ℝ) (τ : ℝ → S), p a ≠ 0 ∧ k ≠ 0 ∧
        ∀ t : ℝ, τ t ∉ R ∧ p (τ t) = Complex.exp (((k*t : ℝ) : ℂ) * Complex.I) * p a) :
    Dᶜ ⊆ R ↔ R = univ := by
  apply Window.bx12 R D hD
  intro a ha
  obtain ⟨p, k, τ, hp, hk, hτ⟩ := phase a ha
  let F : ℝ → S := fun x => τ (Real.arctan x / k)
  let z : ℝ → ℂ := fun x => (Real.arctan x : ℂ) * Complex.I
  have hv (x : ℝ) : p (F x) = Complex.exp (z x) * p a := by
    unfold F z
    rw [(hτ _).2, show k * (Real.arctan x / k) = Real.arctan x by field_simp]
  have him (x : ℝ) : (z x).im = Real.arctan x := by
    simp only [z, Complex.mul_I_im, Complex.ofReal_re]
  have hb (x : ℝ) : -Real.pi < (z x).im ∧ (z x).im ≤ Real.pi := by
    rw [him]
    obtain ⟨hl, hr⟩ := Real.arctan_mem_Ioo x
    constructor <;> linarith [Real.pi_pos]
  refine ⟨F, ?_, fun x => (hτ _).1⟩
  intro x y he
  have h := congrArg p he
  rw [hv x, hv y] at h
  have heq := Complex.exp_inj_of_neg_pi_lt_of_le_pi (hb x).1 (hb x).2 (hb y).1 (hb y).2
    (mul_right_cancel₀ hp h)
  apply Real.arctan_injective
  exact (him x).symm.trans ((congrArg Complex.im heq).trans (him y))

end GGHResidualCH
end
