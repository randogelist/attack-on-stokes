import RoyalCourtWOB.Spine.ReflectSets

/-! Produce a transitive set carrying the semantic schemas, with an
arbitrary prescribed finite list of parameters from the class. -/
namespace RoyalCourtWOB.Codes.Ramified

set_option autoImplicit false
noncomputable section

variable {E : Atoms} {a : StageOrd} {x y : Z}

theorem block_pair (hx : InBlock E a x) (hy : InBlock E a y) :
    InBlock E a ({x,y} : Z) := by
  have he : Inside (InBlock E a) [x,y] := by simp [Inside,hx,hy]
  let q := Form.neg (.both (.neg (.eq 0 1)) (.neg (.eq 0 2)))
  apply pull_set q he (pair_in_model (into_model hx) (into_model hy))
  intro z _
  rw [ZFSet.mem_pair]
  change z = x ∨ z = y ↔ ¬ (z ≠ x ∧ z ≠ y)
  tauto

theorem block_union (hx : InBlock E a x) : InBlock E a (ZFSet.sUnion x) := by
  have he : Inside (InBlock E a) [x] := by simp [Inside,hx]
  apply pull_set (.ex (.both (.mem 0 2) (.mem 1 0))) he (union_in_model (into_model hx))
  intro z _
  rw [ZFSet.mem_sUnion]
  change (∃ y ∈ x, z ∈ y) ↔ ∃ y, model E y ∧ y ∈ x ∧ z ∈ y
  exact ⟨fun ⟨y,hy,hz⟩ => ⟨y,into_model (block_trans hx hy),hy,hz⟩,
    fun ⟨y,_,hy,hz⟩ => ⟨y,hy,hz⟩⟩

theorem block_power (hx : InBlock E a x) :
    ∃ t, InBlock E a t ∧ ∀ y, y ∈ t ↔ InBlock E a y ∧ y ⊆ x := by
  obtain ⟨t,ht,hr⟩ := power_in_model (into_model hx)
  have he : Inside (InBlock E a) [x] := by simp [Inside,hx]
  have hi : InBlock E a t := by
    apply pull_set (.neg (.ex (.both (.mem 0 1) (.neg (.mem 0 2))))) he ht
    intro y hy
    rw [hr,and_iff_right hy]
    change y ⊆ x ↔ ¬ ∃ z, model E z ∧ z ∈ y ∧ z ∉ x
    constructor
    · rintro h ⟨z,_,hz,hn⟩
      exact hn (h hz)
    · intro h z hz
      by_contra hn
      exact h ⟨z,model_transitive hy hz,hz,hn⟩
  exact ⟨t,hi,fun y => ⟨fun h => ⟨block_trans hi h,((hr y).mp h).2⟩,
    fun h => (hr y).mpr ⟨into_model h.1,h.2⟩⟩⟩

theorem block_laws (E : Atoms) (a : StageOrd) : ZFLaws E (InBlock E a) := by
  have he : InBlock E a ∅ := by
    rw [← realCode_empty]
    exact real_in_level E _ _
  have ho : InBlock E a omegaSet := by
    rw [← realCode_univ]
    exact real_in_level E _ _
  refine ⟨fun _ _ => block_trans,?_,he,fun _ _ => block_pair,
    fun _ => block_union,fun _ => block_power,
    ⟨ho,(model_laws E).infinity.2⟩,?_,block_sep E a,block_repl E a⟩
  · intro x y hx hy h
    exact ZFSet.ext (fun z => ⟨fun hz => (h z (block_trans hx hz)).mp hz,
      fun hz => (h z (block_trans hy hz)).mpr hz⟩)
  · intro x hx h
    exact (model_laws E).foundation x (into_model hx) h

/-- All these levels have all real elements. Include the power object
as one of the parameters to guarantee that it is itself a member. -/
theorem set_with_parameters {e : List Z} (he : Inside (model E) e) :
    ∃ S : Z, ZFSet.IsTransitive S ∧ SharedReals (domain S) ∧
      ZFLaws E (domain S) ∧ Inside (domain S) e ∧ ∀ x ∈ S, model E x := by
  have hh : Inside (model E) (reals :: e) :=
    inside_cons.mpr ⟨all_reals_in_model E,he⟩
  obtain ⟨a,ha⟩ := common_limit hh
  obtain ⟨hr,ht⟩ := inside_cons.mp ha
  exact ⟨block E a,level_transitive E _,⟨(block_laws E a).transit,hr⟩,
    block_laws E a,ht,fun _ hx => into_model (E := E) (a := a) hx⟩

end
end RoyalCourtWOB.Codes.Ramified
