import RoyalCourtWOB.Spine.Reflection

/-!
Semantic ZF schemas in a finite syntax. For separation the environment
is [input, domain, parameters...]. For replacement it is
[output, input, domain, parameters...]. The domain slot can be ignored.
The quantifiers of Sat range only over M.
-/
namespace RoyalCourtWOB.Codes.Ramified

set_option autoImplicit false
noncomputable section

def SepSchema (E : Atoms) (M : Z → Prop) : Prop :=
  ∀ (p : Form) (e : List Z) (s : Z), Inside M e → M s →
    ∃ t, M t ∧ ∀ x, x ∈ t ↔ x ∈ s ∧ Sat E M p (x :: s :: e)

def ReplSchema (E : Atoms) (M : Z → Prop) : Prop :=
  ∀ (p : Form) (e : List Z) (s : Z), Inside M e → M s →
    (∀ x ∈ s, ∃! y, M y ∧ Sat E M p (y :: x :: s :: e)) →
    ∃ t, M t ∧ ∀ y, y ∈ t ↔ M y ∧ ∃ x ∈ s, Sat E M p (y :: x :: s :: e)

structure ZFLaws (E : Atoms) (M : Z → Prop) : Prop where
  transit : ∀ x y, M x → y ∈ x → M y
  extensional : ∀ x y, M x → M y → (∀ z, M z → (z ∈ x ↔ z ∈ y)) → x = y
  empty : M ∅
  pairSets : ∀ x y, M x → M y → M ({x,y} : Z)
  unions : ∀ x, M x → M (ZFSet.sUnion x)
  powers : ∀ x, M x → ∃ t, M t ∧ ∀ y, y ∈ t ↔ M y ∧ y ⊆ x
  infinity : M omegaSet ∧ (∅ : Z) ∈ omegaSet ∧ ∀ z ∈ omegaSet, insert z z ∈ omegaSet
  foundation : ∀ x, M x → (∃ y, y ∈ x) → ∃ y ∈ x, ∀ z ∈ x, z ∉ y
  separation : SepSchema E M
  replacement : ReplSchema E M

variable {E : Atoms} {x y : Z}

theorem separate_model (E : Atoms) : SepSchema E (model E) := by
  intro p e s he hs
  let t := ZFSet.sep (fun x => Sat E (model E) p (x :: s :: e)) s
  refine ⟨t,?_,fun _ => ZFSet.mem_sep⟩
  apply bounded_set t (.both (.mem 0 1) p) (e := s :: e) (inside_cons.mpr ⟨hs,he⟩)
  · intro x hx
    exact model_transitive hs (ZFSet.mem_sep.mp hx).1
  · intro x _
    exact ZFSet.mem_sep

theorem replace_model (E : Atoms) : ReplSchema E (model E) := by
  intro p e s he hs total
  obtain ⟨a,ha⟩ := common_limit (E := E) (e := s :: e) (inside_cons.mpr ⟨hs,he⟩)
  let t := limitStage E a
  have hsub : s ⊆ level E t := level_transitive E t s (inside_cons.mp ha).1
  let q := Form.ex (.both (.mem 0 2) (.flipTwo p))
  refine ⟨slice E (level E t) q (s :: e), slice_in_model E t q ha, ?_⟩
  intro y
  rw [slice, ZFSet.mem_sep]
  have hr (hy : y ∈ level E t) :
      Sat E (domain (level E t)) q (y :: s :: e) ↔
        ∃ x, model E x ∧ x ∈ s ∧ Sat E (model E) p (y :: x :: s :: e) :=
    reflect_limit (a := a) (e := y :: s :: e) q (inside_cons.mpr ⟨hy,ha⟩)
  constructor
  · rintro ⟨hy,hq⟩
    obtain ⟨x,_,hx,hp⟩ := (hr hy).mp hq
    exact ⟨⟨t,hy⟩,x,hx,hp⟩
  · rintro ⟨hy,x,hx,hp⟩
    have hh : Inside (domain (level E t)) (x :: s :: e) :=
      inside_cons.mpr ⟨hsub hx,ha⟩
    obtain ⟨w,hw,hpw⟩ := limit_witness (E := E) (a := a)
      (e := x :: s :: e) (p := p) hh ⟨y,hy,hp⟩
    have heq : y = w := (total x hx).unique ⟨hy,hp⟩ ⟨⟨t,hw⟩,hpw⟩
    have hyt : y ∈ level E t := heq.symm ▸ hw
    exact ⟨hyt,(hr hyt).mpr ⟨x,model_transitive hs hx,hx,hp⟩⟩

theorem pair_in_model (hx : model E x) (hy : model E y) : model E ({x,y} : Z) := by
  let q := Form.neg (.both (.neg (.eq 0 1)) (.neg (.eq 0 2)))
  apply bounded_set _ q (E := E) (e := [x,y]) (by simp [Inside,hx,hy])
  · intro z hz
    rcases ZFSet.mem_pair.mp hz with rfl | rfl
    · exact hx
    · exact hy
  · intro z _
    rw [ZFSet.mem_pair]
    change z = x ∨ z = y ↔ ¬ (z ≠ x ∧ z ≠ y)
    tauto

theorem union_in_model (hx : model E x) : model E (ZFSet.sUnion x) := by
  let q := Form.ex (.both (.mem 0 2) (.mem 1 0))
  apply bounded_set _ q (E := E) (e := [x]) (by simp [Inside,hx])
  · intro z hz
    obtain ⟨y,hy,hz⟩ := ZFSet.mem_sUnion.mp hz
    exact model_transitive (model_transitive hx hy) hz
  · intro z _
    rw [ZFSet.mem_sUnion]
    change (∃ y ∈ x, z ∈ y) ↔ ∃ y, model E y ∧ y ∈ x ∧ z ∈ y
    exact ⟨fun ⟨y,hy,hz⟩ => ⟨y,model_transitive hx hy,hy,hz⟩,
      fun ⟨y,_,hy,hz⟩ => ⟨y,hy,hz⟩⟩

theorem power_in_model (hx : model E x) :
    ∃ t, model E t ∧ ∀ y, y ∈ t ↔ model E y ∧ y ⊆ x := by
  let t := ZFSet.sep (model E) (ZFSet.powerset x)
  have ht (y : Z) : y ∈ t ↔ model E y ∧ y ⊆ x := by
    unfold t
    rw [ZFSet.mem_sep, ZFSet.mem_powerset, and_comm]
  refine ⟨t,?_,ht⟩
  let q := Form.neg (.ex (.both (.mem 0 1) (.neg (.mem 0 2))))
  apply bounded_set t q (E := E) (e := [x]) (by simp [Inside,hx])
  · exact fun y hy => ((ht y).mp hy).1
  · intro y hy
    rw [ht, and_iff_right hy]
    change y ⊆ x ↔ ¬ ∃ z, model E z ∧ z ∈ y ∧ z ∉ x
    constructor
    · rintro h ⟨z,_,hz,hn⟩
      exact hn (h hz)
    · intro h z hz
      by_contra hn
      exact h ⟨z,model_transitive hy hz,hz,hn⟩

theorem model_laws (E : Atoms) : ZFLaws E (model E) := by
  have hre := all_reals_in_model E
  have he : model E ∅ := model_transitive hre (ZFSet.mem_powerset.mpr (ZFSet.empty_subset _))
  have ho : model E omegaSet := model_transitive hre
    (ZFSet.mem_powerset.mpr (fun _ hz => hz))
  refine ⟨fun _ _ => model_transitive, ?_, he, fun _ _ => pair_in_model,
    fun _ => union_in_model, fun _ => power_in_model, ?_, ?_,
    separate_model E, replace_model E⟩
  · intro x y hx hy h
    exact ZFSet.ext (fun z => ⟨fun hz => (h z (model_transitive hx hz)).mp hz,
      fun hz => (h z (model_transitive hy hz)).mpr hz⟩)
  · rw [omegaSet_eq_native] at ho ⊢
    exact ⟨ho,ZFSet.omega_zero,fun _ hz => ZFSet.omega_succ hz⟩
  · intro x _ h
    obtain ⟨y,hy,hm⟩ := ZFSet.mem_wf.has_min {y | y ∈ x} h
    exact ⟨y,hy,hm⟩

end
end RoyalCourtWOB.Codes.Ramified
