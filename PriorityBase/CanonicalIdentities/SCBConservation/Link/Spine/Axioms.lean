import SCBConservation.Link.Spine.Semantics

/-!
The project axioms in the universe of ZF sets. Each set has a small type of
members. Taking a range over this type realizes both the replacement scheme
and the disjoint-family form of choice. Parameters in the schemes are kept
at their original values, except for the formula's intentional binders.
-/
set_option autoImplicit false
namespace SCBConservation.Link.Universe

open Function

private theorem image_of_functional (A : V) (R : V → V → Prop)
    (h : ∀ X : V, X ∈ A → ∃ Z : V, ∀ Y : V, R X Y ↔ Y = Z) :
    ∃ B : V, ∀ Y : V, Y ∈ B ↔ ∃ X : V, X ∈ A ∧ R X Y := by
  let f : A → V := fun i => Classical.choose (h i.val i.property)
  refine ⟨ZFSet.range f, fun Y => ?_⟩
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.val, i.property, (Classical.choose_spec (h i.val i.property) Y).mpr hi.symm⟩
  · rintro ⟨X, hX, hR⟩
    exact ⟨⟨X, hX⟩, ((Classical.choose_spec (h X hX) Y).mp hR).symm⟩

private theorem models_separation (ρ : EnvV) (a b x : ℕ) (p : F)
    (ok : ZFAxioms.sepOK a b x p) : sat (ZFAxioms.separation a b x p) ρ := by
  obtain ⟨hab, hax, hbx, hf⟩ := ok
  simp only [ZFAxioms.separation, sat, sat_ex, sat_bi, sat_conj, update_self,
    update_of_ne hbx, update_of_ne hax, update_of_ne hab]
  intro A
  let τ := update ρ a A
  let B := ZFSet.sep (fun X => sat p (update τ x X)) A
  refine ⟨B, fun X => ?_⟩
  rw [update_swap _ b x B X hbx, sat_fresh _ p b B hf]
  exact ZFSet.mem_sep

private theorem models_replacement (ρ : EnvV) (a b x y z : ℕ) (p : F)
    (ok : ZFAxioms.replOK a b x y z p) :
    sat (ZFAxioms.replacement a b x y z p) ρ := by
  obtain ⟨⟨hab, hax, hbx, hfb⟩, hay, hby, hxy, _, _, _, hyz, hfz⟩ := ok
  simp only [ZFAxioms.replacement, ZFAxioms.functionalOn, sat, sat_ex, sat_bi,
    sat_conj, update_self, update_of_ne hax, update_of_ne hyz.symm,
    update_of_ne hby, update_of_ne hay, update_of_ne hab]
  intro A h
  let τ := update ρ a A
  let R : V → V → Prop := fun X Y => sat p (update (update τ x X) y Y)
  have functional : ∀ X : V, X ∈ A → ∃ Z : V, ∀ Y : V, R X Y ↔ Y = Z := by
    intro X hX
    obtain ⟨Z, hZ⟩ := h X hX
    refine ⟨Z, fun Y => ?_⟩
    have e := hZ Y
    rw [update_swap _ z y Z Y hyz.symm, sat_fresh _ p z Z hfz] at e
    exact e
  obtain ⟨B, hB⟩ := image_of_functional A R functional
  refine ⟨B, fun Y => ?_⟩
  rw [hB Y]
  refine exists_congr fun X => and_congr Iff.rfl ?_
  change sat p (update (update τ x X) y Y) ↔
    sat p (update (update (update τ b B) y Y) x X)
  rw [update_swap τ b y B Y hby, update_swap _ b x B X hbx,
    sat_fresh _ p b B hfb, update_swap τ y x Y X hxy.symm]

private theorem transversal :
    ∀ A : V, ((∀ X : V, X ∈ A → ∃ Z : V, Z ∈ X) ∧
      (∀ X Y : V, (X ∈ A ∧ Y ∈ A) → (∃ Z : V, Z ∈ X ∧ Z ∈ Y) → X = Y)) →
      ∃ B : V, ∀ X : V, X ∈ A → ∃ Z : V,
        (Z ∈ X ∧ Z ∈ B) ∧ (∀ W : V, (W ∈ X ∧ W ∈ B) → W = Z) := by
  rintro A ⟨inh, disj⟩
  let f : A → V := fun i => Classical.choose (inh i.val i.property)
  have hf (i : A) : f i ∈ i.val := Classical.choose_spec (inh i.val i.property)
  refine ⟨ZFSet.range f, fun X hX => ?_⟩
  let i : A := ⟨X, hX⟩
  refine ⟨f i, ⟨hf i, ZFSet.mem_range.mpr ⟨i, rfl⟩⟩, ?_⟩
  rintro W ⟨hWX, hWB⟩
  obtain ⟨j, hj⟩ := ZFSet.mem_range.mp hWB
  have hWj : W ∈ j.val := by
    rw [← hj]
    exact hf j
  have hji : j = i := Subtype.ext (disj j.val X ⟨j.property, hX⟩ ⟨W, hWj, hWX⟩)
  exact hj.symm.trans (congrArg f hji)

private theorem inductive_set :
    ∃ A : V, (∃ E : V, E ∈ A ∧ ¬ ∃ Z : V, Z ∈ E) ∧
      (∀ X : V, X ∈ A → ∃ Y : V, Y ∈ A ∧ ∀ Z : V, Z ∈ Y ↔ (Z ∈ X ∨ Z = X)) := by
  refine ⟨ZFSet.omega, ⟨∅, ZFSet.omega_zero, ?_⟩, ?_⟩
  · rintro ⟨Z, hZ⟩
    exact ZFSet.notMem_empty Z hZ
  · intro X hX
    refine ⟨insert X X, ZFSet.omega_succ hX, fun Z => ?_⟩
    exact ZFSet.mem_insert_iff.trans or_comm

private theorem regular_set :
    ∀ A : V, (∃ X : V, X ∈ A) →
      ∃ X : V, X ∈ A ∧ ¬ ∃ Z : V, Z ∈ A ∧ Z ∈ X := by
  rintro A ⟨Y, hY⟩
  have hn : A ≠ ∅ := by
    intro e
    rw [e] at hY
    exact ZFSet.notMem_empty Y hY
  obtain ⟨X, hX, h⟩ := ZFSet.regularity A hn
  refine ⟨X, hX, ?_⟩
  rintro ⟨Z, hZA, hZX⟩
  have hz : Z ∈ A ∩ X := ZFSet.mem_inter.mpr ⟨hZA, hZX⟩
  rw [h] at hz
  exact ZFSet.notMem_empty Z hz

/-- All fixed axioms and all admissible open instances of both schemes. -/
theorem models_zfc (p : F) (hp : ZFC p) (ρ : EnvV) : sat p ρ := by
  cases hp with
  | extensionality =>
    have law : ∀ X Y : V, (∀ Z : V, Z ∈ X ↔ Z ∈ Y) → X = Y :=
      fun _ _ h => ZFSet.ext h
    simpa [ZFAxioms.extensionality, sat, sat_bi, Function.update] using law
  | emptySet =>
    have law : ∃ X : V, ¬ ∃ Y : V, Y ∈ X := by
      refine ⟨∅, ?_⟩
      rintro ⟨Y, hY⟩
      exact ZFSet.notMem_empty Y hY
    simpa [ZFAxioms.emptySet, sat, sat_ex, sat_neg, Function.update] using law
  | pairing =>
    have law : ∀ X Y : V, ∃ B : V, ∀ Z : V, Z ∈ B ↔ (Z = X ∨ Z = Y) :=
      fun X Y => ⟨{X, Y}, fun _ => ZFSet.mem_pair⟩
    simpa [ZFAxioms.pairing, sat, sat_ex, sat_bi, sat_disj, Function.update] using law
  | unionSet =>
    have law : ∀ A : V, ∃ B : V, ∀ Y : V, Y ∈ B ↔ ∃ X : V, X ∈ A ∧ Y ∈ X :=
      fun A => ⟨ZFSet.sUnion A, fun _ => ZFSet.mem_sUnion⟩
    simpa [ZFAxioms.unionSet, sat, sat_ex, sat_bi, sat_conj, Function.update] using law
  | powerSet =>
    have law : ∀ A : V, ∃ B : V, ∀ X : V, X ∈ B ↔ (∀ Y : V, Y ∈ X → Y ∈ A) := by
      intro A
      refine ⟨ZFSet.powerset A, fun X => ?_⟩
      exact ZFSet.mem_powerset.trans ZFSet.subset_def
    simpa [ZFAxioms.powerSet, sat, sat_ex, sat_bi, Function.update] using law
  | infinity =>
    simpa [ZFAxioms.infinity, sat, sat_ex, sat_bi, sat_neg, sat_conj, sat_disj,
      Function.update] using inductive_set
  | foundation =>
    simpa [ZFAxioms.foundation, sat, sat_ex, sat_neg, sat_conj, Function.update]
      using regular_set
  | choice =>
    simpa [ZFAxioms.choice, ZFAxioms.inhabitedMembers, ZFAxioms.disjointFamily,
      ZFAxioms.hasTransversal, sat, sat_ex, sat_conj, Function.update] using transversal
  | separation a b x q ok => exact models_separation ρ a b x q ok
  | replacement a b x y z q ok => exact models_replacement ρ a b x y z q ok

end SCBConservation.Link.Universe
