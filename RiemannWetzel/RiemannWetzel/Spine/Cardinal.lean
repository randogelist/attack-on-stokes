import RiemannWetzel.Spine.Common

/-!
# The cardinal arguments in the Riemann–Wetzel equivalence

The forward direction uses the interpolation property `Rich`. The reverse
direction uses only complex differentiability of the individual functions.
-/

namespace RiemannWetzel

open Set
set_option autoImplicit false

noncomputable section

/-! ## BX18. Finite derivative data and the full Taylor sequence -/

/-- Outside the one exceptional set at `z`, a finite jet is coded by a tuple
of pairs of rationals. The exceptional set need not depend on the order. -/
theorem bx18_finite {S : Set Fn} (hs : Jets S) (z : ℂ) (d : ℕ) :
    ((fun f : Fn => fun i : Fin (d + 1) => iteratedDeriv i.val f z) '' S).Countable := by
  classical
  let V : Fn → Fin (d + 1) → ℂ := fun f i => iteratedDeriv i.val f z
  let decode : (Fin (d + 1) → ℚ × ℚ) → Fin (d + 1) → ℂ :=
    fun q i => ((q i).1 : ℂ) + ((q i).2 : ℂ) * Complex.I
  change (V '' S).Countable
  apply ((countable_range decode).union ((hs z).image V)).mono
  rintro _ ⟨f, hf, rfl⟩
  by_cases hg : GoodAt f z
  · have hq : ∀ i : Fin (d + 1), ∃ q : ℚ × ℚ,
        V f i = (q.1 : ℂ) + (q.2 : ℂ) * Complex.I := by
      intro i
      obtain ⟨a, b, hab⟩ := hg i.val
      exact ⟨(a, b), hab⟩
    choose q hq' using hq
    exact Or.inl ⟨q, funext fun i => (hq' i).symm⟩
  · exact Or.inr ⟨f, ⟨hf, hg⟩, rfl⟩

theorem jets_to_pc {S : Set Fn} (hs : Jets S) : PC S := by
  intro z
  apply ((bx18_finite hs z 0).image (fun v => v 0)).mono
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨(fun i : Fin (0 + 1) => iteratedDeriv i.val f z), ⟨f, hf, rfl⟩, ?_⟩
  change iteratedDeriv 0 f z = f z
  rw [iteratedDeriv_zero]

/-- The value of the full sequence at a single point determines the
entire function, by convergence of the Taylor expansion on the plane. -/
theorem full_jet_injOn {S : Set Fn} (ha : ∀ f ∈ S, Differentiable ℂ f) (z : ℂ) :
    InjOn (fun f : Fn => fun n : ℕ => iteratedDeriv n f z) S := by
  intro f hf g hg he
  funext w
  rw [← Complex.taylorSeries_eq_of_entire (ha f hf) z w,
    ← Complex.taylorSeries_eq_of_entire (ha g hg) z w]
  refine tsum_congr fun n => ?_
  rw [show iteratedDeriv n f z = iteratedDeriv n g z from congrFun he n]

theorem bx18_full {S : Set Fn} (ha : ∀ f ∈ S, Differentiable ℂ f) (z : ℂ) :
    ((fun f : Fn => fun n : ℕ => iteratedDeriv n f z) '' S).Countable ↔ S.Countable :=
  ⟨countable_of_injective_of_countable_image (full_jet_injOn ha z),
    fun h => h.image _⟩

/-! ## The first uncountable ordinal, represented in the small universe -/

private abbrev Stage := (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType

private theorem stage_card : Cardinal.mk Stage = Cardinal.aleph 1 :=
  Cardinal.mk_ord_toType _

private theorem countable_before (i : Stage) : (Iio i).Countable := by
  have hlt : Cardinal.mk (Iio i) < Cardinal.mk Stage := by
    apply Cardinal.mk_Iio_lt
    rw [stage_card]
    exact (Ordinal.type_toType _).symm
  rw [stage_card] at hlt
  exact Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp hlt)

private theorem stage_range_uncountable {α : Type} (f : Stage → α)
    (hi : Function.Injective f) : ¬ (range f).Countable := by
  intro h
  have hh := Cardinal.le_aleph0_iff_set_countable.mpr h
  rw [Cardinal.mk_range_eq f hi, stage_card] at hh
  exact Cardinal.aleph0_lt_aleph_one.not_ge hh

/-! ## BX10. The interpolation implication -/

/-- The first coordinate supplied by `Rich` separates the choices. Each
choice depends only on the earlier points and its own real tag. -/
theorem bx10 {P : Fn → Prop} (h : Rich P) (hc : CH) : JetWetzel P := by
  classical
  obtain ⟨tag, hrich⟩ := h
  unfold CH at hc
  have hr : Cardinal.mk Stage = Cardinal.mk ℝ := stage_card.trans hc.symm
  have hz : Cardinal.mk Stage = Cardinal.mk ℂ := by
    rw [hr, Cardinal.mk_real, Cardinal.mk_complex]
  obtain ⟨points⟩ := Cardinal.eq.mp hz
  obtain ⟨tags⟩ := Cardinal.eq.mp hr
  have choose_at (i : Stage) : ∃ f : Fn, P f ∧ tag f = tags i ∧
      ∀ z ∈ points '' Iio i, GoodAt f z :=
    hrich _ ((countable_before i).image points) (tags i)
  choose F hp ht hj using choose_at
  have hi : Function.Injective F := by
    intro i j hij
    apply tags.injective
    exact (ht i).symm.trans ((congrArg tag hij).trans (ht j))
  have hjets : Jets (range F) := by
    intro z
    obtain ⟨j, rfl⟩ := points.surjective z
    have hinit : (insert j (Iio j)).Countable := (countable_before j).insert j
    apply (hinit.image F).mono
    rintro _ ⟨⟨i, rfl⟩, hbad⟩
    refine ⟨i, ?_, rfl⟩
    rcases lt_trichotomy i j with hij | hij | hij
    · exact Or.inr hij
    · exact Or.inl hij
    · exact (hbad (hj i (points j) ⟨j, hij, rfl⟩)).elim
  refine ⟨range F, stage_range_uncountable F hi, ?_, jets_to_pc hjets, hjets⟩
  rintro _ ⟨i, rfl⟩
  exact hp i

theorem jet_to_wetzel {P : Fn → Prop} (h : JetWetzel P) : Wetzel P := by
  obtain ⟨S, hu, hp, hc, _⟩ := h
  exact ⟨S, hu, hp, hc⟩

/-! ## BX11. The obstruction for arbitrary entire functions -/

/-- The identity principle makes the coincidence set a discrete subspace
of the second countable complex plane. -/
theorem coincidence_countable {f g : Fn} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hne : f ≠ g) : {z : ℂ | f z = g z}.Countable := by
  have af := Complex.analyticOnNhd_univ_iff_differentiable.mpr hf
  have ag := Complex.analyticOnNhd_univ_iff_differentiable.mpr hg
  have hmem : {z : ℂ | f z = g z}ᶜ ∈ Filter.codiscreteWithin (univ : Set ℂ) :=
    (af.eqOn_or_eventually_ne_of_preconnected ag isPreconnected_univ).resolve_left
      (fun he => hne (funext fun z => he (mem_univ z)))
  have hd : IsDiscrete {z : ℂ | f z = g z} := by
    simpa only [inter_univ] using isDiscrete_of_codiscreteWithin hmem
  letI : DiscreteTopology {z : ℂ // f z = g z} := isDiscrete_iff_discreteTopology.mp hd
  exact countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)

private theorem stage_pair_union (Z : Stage × Stage → Set ℂ)
    (hZ : ∀ p, (Z p).Countable) :
    Cardinal.mk (⋃ p, Z p) ≤ Cardinal.aleph 1 := by
  have hω : Cardinal.aleph0 ≤ (Cardinal.aleph 1 : Cardinal.{0}) :=
    Cardinal.aleph0_lt_aleph_one.le
  have hp : Cardinal.mk (Stage × Stage) = Cardinal.aleph 1 := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, stage_card, Cardinal.mul_eq_self hω]
  calc
    _ ≤ Cardinal.sum (fun p => Cardinal.mk (Z p)) :=
      Cardinal.mk_iUnion_le_sum_mk (f := Z)
    _ ≤ Cardinal.sum (fun _ : Stage × Stage => Cardinal.aleph0) :=
      Cardinal.sum_le_sum _ _ (fun p => Cardinal.le_aleph0_iff_set_countable.mpr (hZ p))
    _ = Cardinal.mk (Stage × Stage) * Cardinal.aleph0 := Cardinal.sum_const' _ _
    _ ≤ Cardinal.aleph 1 := Cardinal.mul_le_of_le hω hp.le hω

/-- A pointwise countable, uncountable family of entire functions forces CH.
No regularity of the continuum is used. -/
theorem bx11 {P : Fn → Prop} (h : ∀ f, P f → Differentiable ℂ f)
    (hw : Wetzel P) : CH := by
  classical
  obtain ⟨S, hu, hp, pc⟩ := hw
  have hsize : Cardinal.mk Stage ≤ Cardinal.mk S := by
    rw [stage_card, Cardinal.aleph_one_le_iff]
    exact lt_of_not_ge (fun hle => hu (Cardinal.le_aleph0_iff_set_countable.mp hle))
  obtain ⟨pick⟩ := (Cardinal.le_def Stage S).mp hsize
  let F : Stage → Fn := fun i => (pick i).val
  have hF (i : Stage) : F i ∈ S := (pick i).property
  have hd (i : Stage) : Differentiable ℂ (F i) := h _ (hp _ (hF i))
  have hi : Function.Injective F := fun _ _ he => pick.injective (Subtype.ext he)
  let Z : Stage × Stage → Set ℂ :=
    fun p => {z | p.1 ≠ p.2 ∧ F p.1 z = F p.2 z}
  have hZ (p : Stage × Stage) : (Z p).Countable := by
    by_cases hne : p.1 = p.2
    · have he : Z p = ∅ := by simp [Z, hne]
      rw [he]
      exact countable_empty
    · exact (coincidence_countable (hd p.1) (hd p.2) (hi.ne hne)).mono
        (fun _ hz => hz.2)
  have hcover : (univ : Set ℂ) ⊆ ⋃ p, Z p := by
    intro z _
    by_contra hn
    have hinj : Function.Injective (fun i => F i z) := by
      intro i j hij
      by_contra hne
      exact hn (mem_iUnion.mpr ⟨(i, j), hne, hij⟩)
    apply stage_range_uncountable _ hinj
    apply (pc z).mono
    rintro _ ⟨i, rfl⟩
    exact ⟨F i, hF i, rfl⟩
  have hc := (Cardinal.mk_le_mk_of_subset hcover).trans (stage_pair_union Z hZ)
  rw [Cardinal.mk_univ_complex] at hc
  unfold CH
  rw [Cardinal.mk_real]
  exact le_antisymm hc Cardinal.aleph_one_le_continuum

end
end RiemannWetzel
