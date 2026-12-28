import HilbertXII.Reductions.Spine.Marker
import HilbertXII.Dirichlet.Spine.Energy

/-! BX118–119. Minima for a prescribed finite orbit rule. -/

noncomputable section
namespace HilbertXII.Reductions

open HilbertXII.Dirichlet
open scoped Classical

variable {G Ω : Type*} [CommGroup G] [Fintype G] {l : ℕ}

/-- Arbitrary linear combinations of translates, even with complex
coefficients, cannot introduce a missing nontrivial mode. -/
theorem translated_support (U : Fin l → G → ℂ) (w : Fin l → G → ℂ) (c : ℂ)
    {χ : G →* ℂˣ} (hne : χ ≠ 1)
    (hv : mode χ (fun g => c + ∑ i, ∑ t, w i t * U i (t * g)) ≠ 0) :
    ∃ i, mode χ (U i) ≠ 0 := by
  by_contra! h
  have hz (i : Fin l) (t : G) : (∑ g, (χ g : ℂ) * U i (t * g)) = 0 := by
    have ha := mode_translation_sub χ (U i) t
    simp only [mode, mul_sub, Finset.sum_sub_distrib] at ha
    have hi := h i
    unfold mode at hi
    simpa only [hi, sub_zero, mul_zero] using ha
  have hc : (∑ g, (χ g : ℂ) * c) = 0 := mode_const hne c
  apply hv
  simp only [mode, mul_add, Finset.mul_sum, Finset.sum_add_distrib, hc, zero_add]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  calc
    _ = w i t * ∑ g, (χ g : ℂ) * U i (t * g) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = 0 := by rw [hz, mul_zero]

private theorem extend_char (J : Subgroup G) (ψ : J →* ℂˣ) :
    ∃ χ : G →* ℂˣ, χ.comp J.subtype = ψ :=
  MonoidHom.domRestrict_surjective ℂ J ψ

section Normal
variable [Fintype Ω] (J : Subgroup G) (q : (J →* ℂˣ) → Ω)

/-- q labels the orbit of the restricted character, with any inversion
in (197) absorbed into the definition of q. -/
def neededLabels : Finset Ω :=
  if J = ⊤ then Finset.univ.erase (q 1) else Finset.univ

theorem neededLabels_card :
    (neededLabels J q).card = Fintype.card Ω - (if J = ⊤ then 1 else 0) := by
  unfold neededLabels
  split_ifs
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  · simp

theorem neededLabels_mem (hq : Function.Surjective q)
    (h1 : ∀ ψ, q ψ = q 1 ↔ ψ = 1) (a : Ω) :
    a ∈ neededLabels J q ↔ ∃ χ : G →* ℂˣ, χ ≠ 1 ∧ q (χ.comp J.subtype) = a := by
  constructor
  · intro ha
    obtain ⟨ψ, rfl⟩ := hq a
    by_cases hψ : ψ = 1
    · subst ψ
      have hJ : J ≠ ⊤ := by
        intro he
        unfold neededLabels at ha
        rw [if_pos he] at ha
        exact (Finset.mem_erase.mp ha).1 rfl
      have hex : ∃ t : G, t ∉ J := by
        by_contra! h
        exact hJ (top_unique fun t _ => h t)
      obtain ⟨t, ht⟩ := hex
      have hn : ∃ χ : G →* ℂˣ, (∀ y ∈ J, χ y = 1) ∧ χ t ≠ 1 := by
        by_contra! h
        exact ht ((CommGroup.forall_monoidHom_apply_eq_one_iff ℂ J t).mp h)
      obtain ⟨χ, hχ, hne⟩ := hn
      refine ⟨χ, fun he => hne (by simp [he]), ?_⟩
      exact congrArg q (MonoidHom.ext fun j => hχ j j.property)
    obtain ⟨χ, he⟩ := extend_char J ψ
    refine ⟨χ, ?_, congrArg q he⟩
    intro hχ
    apply hψ
    rw [← he, hχ] <;> rfl
  · rintro ⟨χ, hχ, rfl⟩
    unfold neededLabels
    split_ifs with h
    · refine Finset.mem_erase.mpr ⟨fun he => hχ ?_, Finset.mem_univ _⟩
      apply MonoidHom.ext
      intro g
      exact DFunLike.congr_fun ((h1 _).mp he) (⟨g, by rw [h]; trivial⟩ : J)
    · exact Finset.mem_univ _

/-- Each row can supply at most one label. This counts arbitrary lists
and permits repeated labels. -/
theorem normal_count_lower (hq : Function.Surjective q)
    (h1 : ∀ ψ, q ψ = q 1 ↔ ψ = 1) (seed : Fin l → Ω)
    (hcov : ∀ χ : G →* ℂˣ, χ ≠ 1 → ∃ i, q (χ.comp J.subtype) = seed i) :
    Fintype.card Ω - (if J = ⊤ then 1 else 0) ≤ l := by
  rw [← neededLabels_card J q]
  have hs : neededLabels J q ⊆ Finset.univ.image seed := by
    intro a ha
    obtain ⟨χ, hχ, rfl⟩ := (neededLabels_mem J q hq h1 a).mp ha
    obtain ⟨i, hi⟩ := hcov χ hχ
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi.symm⟩
  simpa using (Finset.card_le_card hs).trans Finset.card_image_le

theorem normal_linear_lower (hq : Function.Surjective q)
    (h1 : ∀ ψ, q ψ = q 1 ↔ ψ = 1) (seed : Fin l → Ω) (U w : Fin l → G → ℂ)
    (c : ℂ) (hs : ∀ i (χ : G →* ℂˣ), mode χ (U i) ≠ 0 →
      q (χ.comp J.subtype) = seed i)
    (hfull : ∀ χ, mode χ (fun g => c + ∑ i, ∑ t, w i t * U i (t * g)) ≠ 0) :
    Fintype.card Ω - (if J = ⊤ then 1 else 0) ≤ l := by
  apply normal_count_lower J q hq h1 seed
  intro χ hχ
  obtain ⟨i, hi⟩ := translated_support U w c hχ (hfull χ)
  exact ⟨i, hs i χ hi⟩

/-- An injective list at the lower bound covers all nontrivial modes. -/
theorem normal_count_attained (hq : Function.Surjective q)
    (h1 : ∀ ψ, q ψ = q 1 ↔ ψ = 1) :
    ∃ seed : Fin (Fintype.card Ω - (if J = ⊤ then 1 else 0)) → Ω,
      Function.Injective seed ∧
      ∀ χ : G →* ℂˣ, χ ≠ 1 → ∃ i, q (χ.comp J.subtype) = seed i := by
  have hc : Fintype.card ↥(neededLabels J q) =
      Fintype.card Ω - (if J = ⊤ then 1 else 0) := by
    rw [Fintype.card_coe, neededLabels_card]
  rw [← hc]
  let e := (Fintype.equivFin ↥(neededLabels J q)).symm
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, ?_⟩
  intro χ hχ
  let a : ↥(neededLabels J q) :=
    ⟨_, (neededLabels_mem J q hq h1 _).mpr ⟨χ, hχ, rfl⟩⟩
  exact ⟨e.symm a, congrArg Subtype.val (e.apply_symm_apply a).symm⟩

end Normal

section Dual
variable {D : Type*} [CommGroup D] [Finite D]

private theorem character_power_one (ψ : D →* ℂˣ) (x : D) (hx : ψ x = 1) (k : ℕ) :
    (ψ ^ k) x = 1 := by
  rw [MonoidHom.pow_apply, hx, one_pow]

/-- A list of characters separates points iff it generates the dual. -/
def Separating (b : Fin l → D →* ℂˣ) : Prop :=
  ∀ x : D, (∀ i, b i x = 1) → x = 1

theorem separating_iff_generate (b : Fin l → D →* ℂˣ) :
    Separating b ↔ Subgroup.closure (Set.range b) = ⊤ := by
  letI : Finite (D →* ℂˣ) := Finite.of_injective _
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity D ℂ).some.injective
  haveI : HasEnoughRootsOfUnity ℂ (Monoid.exponent (D →* ℂˣ)) := by
    rw [Monoid.exponent_eq_of_mulEquiv
      (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity D ℂ).some]
    infer_instance
  constructor
  · intro hb
    apply top_unique
    intro ψ _
    apply (CommGroup.forall_monoidHom_apply_eq_one_iff ℂ (Subgroup.closure (Set.range b)) ψ).mp
    intro φ hφ
    have he : CommGroup.monoidHomMonoidHomEquiv D ℂ φ = 1 := by
      apply hb
      intro i
      rw [CommGroup.apply_monoidHomMonoidHomEquiv]
      exact hφ _ (Subgroup.subset_closure ⟨i, rfl⟩)
    rw [← CommGroup.apply_monoidHomMonoidHomEquiv ℂ ψ φ, he, map_one]
  · intro h x hx
    apply (CommGroup.forall_apply_eq_apply_iff D (M := ℂ)).mp
    intro ψ
    let ev : (D →* ℂˣ) →* ℂˣ :=
      { toFun := fun χ => χ x, map_one' := rfl, map_mul' := fun _ _ => rfl }
    have hle : Subgroup.closure (Set.range b) ≤ ev.ker := by
      apply (Subgroup.closure_le ev.ker).mpr
      rintro _ ⟨i, rfl⟩
      exact hx i
    rw [map_one]
    exact hle (show ψ ∈ Subgroup.closure (Set.range b) by rw [h]; trivial)

private theorem separating_exists (D : Type*) [CommGroup D] [Finite D] :
    ∃ n : ℕ, ∃ b : Fin n → D →* ℂˣ, Separating b := by
  letI := Fintype.ofFinite D
  let e := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity D ℂ).some
  let f := (Fintype.equivFin D).symm.trans e.symm.toEquiv
  refine ⟨_, f, fun x hx => ?_⟩
  apply (CommGroup.forall_apply_eq_apply_iff D (M := ℂ)).mp
  intro χ
  obtain ⟨i, rfl⟩ := f.surjective χ
  rw [map_one]
  exact hx i

/-- The generator number of the finite dual, isomorphic to D. -/
def dualRank (D : Type*) [CommGroup D] [Finite D] : ℕ :=
  Nat.find (separating_exists D)

theorem dualRank_le (b : Fin l → D →* ℂˣ) (hb : Separating b) : dualRank D ≤ l :=
  Nat.find_min' (separating_exists D) ⟨b, hb⟩

theorem dualRank_spec (D : Type*) [CommGroup D] [Finite D] :
    ∃ b : Fin (dualRank D) → D →* ℂˣ, Separating b :=
  Nat.find_spec (separating_exists D)

/-- Repeated labels could be compressed, contradicting minimal size.
Only the fact that an orbit consists of powers is used here. -/
theorem minimal_labels_injective (q : (D →* ℂˣ) → Ω)
    (hp : ∀ ψ φ, q ψ = q φ → ∃ k : ℕ, ψ = φ ^ k)
    (b : Fin (dualRank D) → D →* ℂˣ) (hb : Separating b) :
    Function.Injective (fun i => q (b i)) := by
  let f := fun i => q (b i)
  let s := Finset.univ.image f
  have hr (a : ↥s) : ∃ i, f i = a.val := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp a.property
    exact ⟨i, hi⟩
  choose r h using hr
  let e := (Fintype.equivFin ↥s).symm
  have hsep : Separating (fun i => b (r (e i))) := by
    intro x hx
    apply hb
    intro j
    let a : ↥s := ⟨f j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
    have he : f j = f (r (e (e.symm a))) := by
      rw [e.apply_symm_apply]
      exact (h a).symm
    obtain ⟨k, hk⟩ := hp (b j) (b (r (e (e.symm a)))) he
    rw [hk]
    exact character_power_one _ x (hx (e.symm a)) k
  have hc : dualRank D ≤ s.card := by
    simpa only [Fintype.card_coe] using dualRank_le _ hsep
  have heq : (Finset.univ.image f).card =
      (Finset.univ : Finset (Fin (dualRank D))).card := by
    refine le_antisymm Finset.card_image_le ?_
    simpa using hc
  have hi := Finset.card_image_iff.mp heq
  exact fun _ _ he => hi (Finset.mem_univ _) (Finset.mem_univ _) he

end Dual

section Field
variable (J : Subgroup G)

/-- Character separation is the Fourier form of trivial stabilizer. -/
def ModeSeparation (v : G → ℂ) : Prop :=
  ∀ t : G, (∀ χ, mode χ v ≠ 0 → χ t = 1) → t = 1

/-- Restricting arbitrary seed support to J gives only powers of the
listed characters. This already forces the rank and nonempty-list bounds. -/
theorem field_count_lower [Nontrivial G] (v : G → ℂ) (b : Fin l → J →* ℂˣ)
    (hsep : ModeSeparation v)
    (hs : ∀ χ : G →* ℂˣ, χ ≠ 1 → mode χ v ≠ 0 →
      ∃ i, ∃ k : ℕ, χ.comp J.subtype = b i ^ k) :
    max 1 (dualRank J) ≤ l := by
  refine max_le ?_ (dualRank_le b ?_)
  · obtain ⟨t, ht⟩ := exists_ne (1 : G)
    by_contra! h
    apply ht
    apply hsep
    intro χ hχ
    by_cases he : χ = 1
    · simp [he]
    obtain ⟨i, _⟩ := hs χ he hχ
    exact False.elim (by have hi := i.isLt; omega)
  · intro x hx
    apply Subtype.ext
    apply hsep
    intro χ hχ
    by_cases he : χ = 1
    · simp [he]
    obtain ⟨i, k, hk⟩ := hs χ he hχ
    change χ.comp J.subtype x = 1
    rw [hk]
    exact character_power_one _ x (hx i) k

/-- One complete fiber supplies the annihilator of J by taking ratios.
A separating family then detects the remaining points inside J. -/
theorem fibers_separate (b : Fin l → J →* ℂˣ) (hl : 0 < l)
    (hb : Separating b) (v : G → ℂ)
    (hf : ∀ i (χ : G →* ℂˣ), χ.comp J.subtype = b i → χ ≠ 1 → mode χ v ≠ 0) :
    ModeSeparation v := by
  intro t ht
  have hall (i : Fin l) (χ : G →* ℂˣ) (he : χ.comp J.subtype = b i) : χ t = 1 := by
    by_cases h : χ = 1
    · simp [h]
    exact ht χ (hf i χ he h)
  have htJ : t ∈ J := by
    apply (CommGroup.forall_monoidHom_apply_eq_one_iff ℂ J t).mp
    intro φ hφ
    let i : Fin l := ⟨0, hl⟩
    obtain ⟨χ, he⟩ := extend_char J (b i)
    have hprod : (φ * χ).comp J.subtype = b i := by
      rw [← he]
      apply MonoidHom.ext
      intro x
      change φ x * χ x = χ x
      rw [hφ _ x.property, one_mul]
    have h := hall i (φ * χ) hprod
    rw [MonoidHom.mul_apply, hall i χ he, mul_one] at h
    exact h
  have hx : (⟨t, htJ⟩ : J) = 1 := by
    apply hb
    intro i
    obtain ⟨χ, he⟩ := extend_char J (b i)
    rw [← he]
    exact hall i χ he
  exact congrArg Subtype.val hx

/-- The sharp count for a nontrivial field, stated uniformly for all
rows realizing the chosen fibers. The trivial subgroup needs one fiber. -/
theorem field_count_attained :
    ∃ b : Fin (max 1 (dualRank J)) → J →* ℂˣ, ∀ v : G → ℂ,
      (∀ i (χ : G →* ℂˣ), χ.comp J.subtype = b i → χ ≠ 1 → mode χ v ≠ 0) →
      ModeSeparation v := by
  obtain ⟨b, hb⟩ := dualRank_spec J
  by_cases h : 1 ≤ dualRank J
  · rw [max_eq_right h]
    exact ⟨b, fibers_separate J b h hb⟩
  · rw [max_eq_left (by omega : dualRank J ≤ 1)]
    refine ⟨fun _ => 1, fibers_separate J _ (by decide : 0 < 1) ?_⟩
    intro x _
    apply hb
    intro i
    exact False.elim (by have hi := i.isLt; omega)

/-- Injective orbit representatives for the field minimum. -/
theorem field_labels_attained (q : (J →* ℂˣ) → Ω)
    (hp : ∀ ψ φ, q ψ = q φ → ∃ k : ℕ, ψ = φ ^ k) :
    ∃ seed : Fin (max 1 (dualRank J)) → Ω, Function.Injective seed ∧
      ∀ v : G → ℂ, (∀ i (χ : G →* ℂˣ),
        q (χ.comp J.subtype) = seed i → χ ≠ 1 → mode χ v ≠ 0) →
      ModeSeparation v := by
  obtain ⟨b, hb⟩ := dualRank_spec J
  by_cases h : 1 ≤ dualRank J
  · rw [max_eq_right h]
    refine ⟨fun i => q (b i), minimal_labels_injective q hp b hb, ?_⟩
    intro v hv
    exact fibers_separate J b h hb v fun i χ he => hv i χ (congrArg q he)
  · rw [max_eq_left (by omega : dualRank J ≤ 1)]
    refine ⟨fun _ => q 1, fun _ _ _ => Subsingleton.elim _ _, ?_⟩
    intro v hv
    refine fibers_separate J (fun _ : Fin 1 => 1) (by decide) ?_ v ?_
    · intro x _
      apply hb
      intro i
      exact False.elim (by have hi := i.isLt; omega)
    · exact fun i χ he => hv i χ (congrArg q he)

/-- For the trivial ray group the empty list and the constant row suffice. -/
theorem zero_seed_field [Subsingleton G] : ModeSeparation (fun _ : G => (1 : ℂ)) :=
  fun _ _ => Subsingleton.elim _ _

end Field
end HilbertXII.Reductions
end
