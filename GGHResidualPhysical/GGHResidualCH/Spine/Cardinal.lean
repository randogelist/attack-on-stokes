import RiemannWetzel.main

/-!
Sharp cardinal restriction for arbitrary sets of real observation times.
The selection lemma separates interpolation from the cardinal argument.
-/

noncomputable section
namespace GGHResidualCH
open Set RiemannWetzel
set_option autoImplicit false

private abbrev Stage := (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType

private theorem stageCard : Cardinal.mk Stage = Cardinal.aleph 1 :=
  Cardinal.mk_ord_toType _

private theorem before (i : Stage) : (Iio i).Countable := by
  have hlt : Cardinal.mk (Iio i) < Cardinal.mk Stage := by
    apply Cardinal.mk_Iio_lt
    rw [stageCard]
    exact (Ordinal.type_toType _).symm
  rw [stageCard] at hlt
  exact Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp hlt)

private theorem uncountableRange {α : Type} (f : Stage → α)
    (hi : Function.Injective f) : ¬ (range f).Countable := by
  intro h
  have hh := Cardinal.le_aleph0_iff_set_countable.mpr h
  rw [Cardinal.mk_range_eq f hi, stageCard] at hh
  exact Cardinal.aleph0_lt_aleph_one.not_ge hh

private theorem pairUnion (C : Stage × Stage → Set ℝ)
    (hc : ∀ p, (C p).Countable) :
    Cardinal.mk (⋃ p, C p) ≤ Cardinal.aleph 1 := by
  have hω : Cardinal.aleph0 ≤ (Cardinal.aleph 1 : Cardinal.{0}) :=
    Cardinal.aleph0_lt_aleph_one.le
  have hp : Cardinal.mk (Stage × Stage) = Cardinal.aleph 1 := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, stageCard, Cardinal.mul_eq_self hω]
  calc
    _ ≤ Cardinal.sum (fun p => Cardinal.mk (C p)) :=
      Cardinal.mk_iUnion_le_sum_mk (f := C)
    _ ≤ Cardinal.sum (fun _ : Stage × Stage => Cardinal.aleph0) :=
      Cardinal.sum_le_sum _ _ (fun p => Cardinal.le_aleph0_iff_set_countable.mpr (hc p))
    _ = Cardinal.mk (Stage × Stage) * Cardinal.aleph0 := Cardinal.sum_const' _ _
    _ ≤ Cardinal.aleph 1 := Cardinal.mul_le_of_le hω hp.le hω

/-- BX03. Only coincidences within E need to be countable. -/
theorem upper {Z : Type} {E : Set ℝ} {S : Set (ℝ → Z)}
    (hu : ¬ S.Countable)
    (hpc : ∀ t ∈ E, ((fun f : ℝ → Z => f t) '' S).Countable)
    (hco : ∀ f ∈ S, ∀ g ∈ S, f ≠ g → {t | t ∈ E ∧ f t = g t}.Countable) :
    Cardinal.mk E ≤ Cardinal.aleph 1 := by
  classical
  have hsize : Cardinal.mk Stage ≤ Cardinal.mk S := by
    rw [stageCard, Cardinal.aleph_one_le_iff]
    exact lt_of_not_ge (fun hle => hu (Cardinal.le_aleph0_iff_set_countable.mp hle))
  obtain ⟨pick⟩ := (Cardinal.le_def Stage S).mp hsize
  let F : Stage → ℝ → Z := fun i => (pick i).val
  have hF (i : Stage) : F i ∈ S := (pick i).property
  have hi : Function.Injective F := fun _ _ he => pick.injective (Subtype.ext he)
  let C : Stage × Stage → Set ℝ :=
    fun p => {t | p.1 ≠ p.2 ∧ t ∈ E ∧ F p.1 t = F p.2 t}
  have hC (p : Stage × Stage) : (C p).Countable := by
    by_cases h : p.1 = p.2
    · have he : C p = ∅ := by simp [C, h]
      rw [he]
      exact countable_empty
    · exact (hco _ (hF p.1) _ (hF p.2) (hi.ne h)).mono (fun _ ht => ht.2)
  have hc : E ⊆ ⋃ p, C p := by
    intro t ht
    by_contra hn
    have hinj : Function.Injective (fun i => F i t) := by
      intro i j hij
      by_contra hne
      exact hn (mem_iUnion.mpr ⟨(i, j), hne, ht, hij⟩)
    apply uncountableRange _ hinj
    apply (hpc t ht).mono
    rintro _ ⟨i, rfl⟩
    exact ⟨F i, hF i, rfl⟩
  exact (Cardinal.mk_le_mk_of_subset hc).trans (pairUnion C hC)

/-- BX04 and the ordinal step of BX09. An arbitrary countable-node
interpolator may be used. The output controls a single exceptional set per
observation, independently of jet order. The empty E is allowed. -/
theorem taggedSelection {α : Type} (E : Set ℝ)
    (he : Cardinal.mk E ≤ Cardinal.aleph 1)
    (P : α → Prop) (good : α → ℝ → Prop)
    (tag : α → ℝ)
    (h : ∀ D : Set ℝ, D.Countable → ∀ r : ℝ,
      ∃ f, P f ∧ tag f = r ∧ ∀ t ∈ D, good f t) :
    ∃ S : Set α, (¬ S.Countable) ∧ (∀ f ∈ S, P f) ∧
      ∀ t ∈ E, {f | f ∈ S ∧ ¬ good f t}.Countable := by
  classical
  have hpoints : Cardinal.mk E ≤ Cardinal.mk Stage := he.trans_eq stageCard.symm
  obtain ⟨j⟩ := (Cardinal.le_def E Stage).mp hpoints
  have htags : Cardinal.mk Stage ≤ Cardinal.mk ℝ := by
    rw [stageCard, Cardinal.mk_real]
    exact Cardinal.aleph_one_le_continuum
  obtain ⟨tags⟩ := (Cardinal.le_def Stage ℝ).mp htags
  -- Pad unused indices by a single node. This works even if E is empty.
  let point : Stage → ℝ :=
    fun i => if a : ∃ t : E, j t = i then a.choose.val else 0
  have point_j (t : E) : point (j t) = t.val := by
    have a : ∃ u : E, j u = j t := ⟨t, rfl⟩
    dsimp only [point]
    rw [dif_pos a]
    exact congrArg Subtype.val (j.injective a.choose_spec)
  have step (i : Stage) :
      ∃ f, P f ∧ tag f = tags i ∧ ∀ t ∈ point '' Iio i, good f t :=
    h _ ((before i).image point) (tags i)
  choose F hp ht hg using step
  have hi : Function.Injective F := by
    intro i k hik
    apply tags.injective
    exact (ht i).symm.trans ((congrArg tag hik).trans (ht k))
  refine ⟨range F, uncountableRange F hi, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hp i
  · intro t hE
    let x : E := ⟨t, hE⟩
    apply (((before (j x)).insert (j x)).image F).mono
    rintro _ ⟨⟨i, rfl⟩, hbad⟩
    refine ⟨i, ?_, rfl⟩
    rcases lt_trichotomy i (j x) with hij | hij | hij
    · exact Or.inr hij
    · exact Or.inl hij
    · exact (hbad (hg i t ⟨j x, hij, point_j x⟩)).elim

/-- AX01. No separate spectral or CH premise. -/
theorem richAdmissible : Rich Admissible := by
  obtain ⟨D, hx, hb⟩ := xiExpansion_localBlock
  obtain ⟨tag, hh⟩ := Spectrum.rich_confined xi_ray_growth hx
    (Spectrum.all_heights_infinite (Spectrum.bx03 hx)).nonempty hb
  refine ⟨tag, ?_⟩
  intro A hA r
  obtain ⟨f, hf, ht, hg⟩ := hh _ hA r
  exact ⟨f, hf.1, ht, hg⟩

/-- BX04 for arbitrary observation sets, including those of size strictly
less than the continuum in a model of failure of CH. -/
theorem scalarFamily (E : Set ℝ) (he : Cardinal.mk E ≤ Cardinal.aleph 1) :
    ∃ S : Set Fn, (¬ S.Countable) ∧ (∀ f ∈ S, Admissible f) ∧
      ∀ t ∈ E, {f | f ∈ S ∧ ¬ GoodAt f (t : ℂ)}.Countable := by
  obtain ⟨tag, h⟩ := richAdmissible
  apply taggedSelection E he Admissible (fun f t => GoodAt f (t : ℂ)) tag
  intro D hD r
  obtain ⟨f, hf, ht, hg⟩ := h _ (hD.image (fun t : ℝ => (t : ℂ))) r
  exact ⟨f, hf, ht, fun t hD' => hg _ ⟨t, hD', rfl⟩⟩

/-- Equation (10), local at one prescribed t. -/
theorem finiteJetAt {S : Set Fn} {t : ℝ}
    (h : {f | f ∈ S ∧ ¬ GoodAt f (t : ℂ)}.Countable) (m : ℕ) :
    ((fun f : Fn => fun i : Fin (m+1) => iteratedDeriv i.val f (t : ℂ)) '' S).Countable := by
  classical
  let V : Fn → Fin (m+1) → ℂ := fun f i => iteratedDeriv i.val f (t : ℂ)
  let decode : (Fin (m+1) → ℚ × ℚ) → Fin (m+1) → ℂ :=
    fun q i => ((q i).1 : ℂ) + ((q i).2 : ℂ) * Complex.I
  change (V '' S).Countable
  apply ((countable_range decode).union (h.image V)).mono
  rintro _ ⟨f, hf, rfl⟩
  by_cases hg : GoodAt f (t : ℂ)
  · have hq : ∀ i : Fin (m+1), ∃ q : ℚ × ℚ,
        V f i = (q.1 : ℂ) + (q.2 : ℂ) * Complex.I := by
      intro i
      obtain ⟨a, b, hab⟩ := hg i.val
      exact ⟨(a, b), hab⟩
    choose q hq' using hq
    exact Or.inl ⟨q, funext fun i => (hq' i).symm⟩
  · exact Or.inr ⟨f, ⟨hf, hg⟩, rfl⟩

/-- BX08. The lower bound uses the open interval, so that no endpoint
adjustment enters into the continuum computation. -/
theorem intervalCH : Cardinal.mk (Set.Icc (0 : ℝ) 1) ≤ Cardinal.aleph 1 ↔ CH := by
  unfold CH
  constructor
  · intro h
    have sub : Ioo (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := fun _ h' => ⟨h'.1.le, h'.2.le⟩
    have hc := (Cardinal.mk_le_mk_of_subset sub).trans h
    rw [Cardinal.mk_Ioo_real (show (0 : ℝ) < 1 by norm_num)] at hc
    rw [Cardinal.mk_real]
    exact le_antisymm hc Cardinal.aleph_one_le_continuum
  · intro h
    have hi : Function.Injective (fun x : Icc (0 : ℝ) 1 => x.val) :=
      fun _ _ he => Subtype.ext he
    exact (Cardinal.mk_le_of_injective hi).trans_eq h

end GGHResidualCH
end
