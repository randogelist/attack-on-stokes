import RoyalCourtWOB.Spine.Schemas

/-! A set uniquely specified over the whole hierarchy by a membership
rule with parameters in a reflecting level is itself in that level. -/
namespace RoyalCourtWOB.Codes.Ramified

set_option autoImplicit false
noncomputable section

def block (E : Atoms) (a : StageOrd) : Z := level E (limitStage E a)
abbrev InBlock (E : Atoms) (a : StageOrd) : Z → Prop := domain (block E a)

variable {E : Atoms} {a : StageOrd} {x y : Z} {e : List Z}

theorem into_model (h : InBlock E a x) : model E x := ⟨limitStage E a,h⟩

theorem block_trans (hx : InBlock E a x) (hy : y ∈ x) : InBlock E a y :=
  level_transitive E (limitStage E a) x hx hy

theorem block_truth (p : Form) (h : Inside (InBlock E a) e) :
    Sat E (InBlock E a) p e ↔ Sat E (model E) p e :=
  reflect_limit (a := a) p h

def description (p : Form) : Form :=
  .neg (.ex (.neg (.same (.mem 0 1) (.omitSecond p))))

theorem description_iff (E : Atoms) (p : Form) (x : Z) (e : List Z) :
    Sat E (model E) (description p) (x :: e) ↔
      ∀ y, model E y → (y ∈ x ↔ Sat E (model E) p (y :: e)) := by
  change (¬ ∃ y, model E y ∧ ¬ (y ∈ x ↔ Sat E (model E) p (y :: e))) ↔ _
  constructor
  · intro hn y hy
    by_contra hb
    exact hn ⟨y,hy,hb⟩
  · rintro h ⟨y,hy,hn⟩
    exact hn (h y hy)

/-- Reflection locates a witness. Extensionality identifies it with
the specified external object, including all of that object's elements. -/
theorem pull_set (p : Form) (he : Inside (InBlock E a) e) (hx : model E x)
    (rule : ∀ y, model E y → (y ∈ x ↔ Sat E (model E) p (y :: e))) :
    InBlock E a x := by
  obtain ⟨w,hw,h⟩ := limit_witness (E := E) (a := a) (p := description p) he
    ⟨x,hx,(description_iff E p x e).mpr rule⟩
  have hh := (description_iff E p w e).mp h
  have hwe : w = x := (model_laws E).extensional w x ⟨_,hw⟩ hx
    (fun z hz => (hh z hz).trans (rule z hz).symm)
  exact hwe ▸ hw

theorem unique_up (p : Form) (he : Inside (InBlock E a) e)
    (hu : ∃! y, InBlock E a y ∧ Sat E (InBlock E a) p (y :: e)) :
    ∃! y, model E y ∧ Sat E (model E) p (y :: e) := by
  obtain ⟨y,⟨hy,hp⟩,uniq⟩ := hu
  have hey : Inside (InBlock E a) (y :: e) := inside_cons.mpr ⟨hy,he⟩
  refine ⟨y,⟨into_model hy,(block_truth p hey).mp hp⟩,?_⟩
  rintro z ⟨hz,hq⟩
  by_contra hne
  let q := Form.both (.neg (.eq 0 1)) (.omitSecond p)
  have hbad : Sat E (model E) q (z :: y :: e) := ⟨hne,hq⟩
  obtain ⟨w,hw,hh⟩ := limit_witness (E := E) (a := a) (p := q) hey ⟨z,hz,hbad⟩
  change w ≠ y ∧ Sat E (model E) p (w :: e) at hh
  have hew : Inside (InBlock E a) (w :: e) := inside_cons.mpr ⟨hw,he⟩
  exact hh.1 (uniq w ⟨hw,(block_truth p hew).mpr hh.2⟩)

theorem block_sep (E : Atoms) (a : StageOrd) : SepSchema E (InBlock E a) := by
  intro p e s he hs
  obtain ⟨t,ht,hr⟩ := separate_model E p e s
    (he.weaken (fun _ hx => into_model hx)) (into_model hs)
  have hes : Inside (InBlock E a) (s :: e) := inside_cons.mpr ⟨hs,he⟩
  refine ⟨t,pull_set (.both (.mem 0 1) p) hes ht (fun x _ => hr x),?_⟩
  intro x
  rw [hr]
  exact and_congr_right (fun hx => (block_truth (E := E) (a := a)
    (e := x :: s :: e) p (inside_cons.mpr ⟨block_trans hs hx,hes⟩)).symm)

theorem block_repl (E : Atoms) (a : StageOrd) : ReplSchema E (InBlock E a) := by
  intro p e s he hs total
  have hes : Inside (InBlock E a) (s :: e) := inside_cons.mpr ⟨hs,he⟩
  have hex (x : Z) (hx : x ∈ s) : Inside (InBlock E a) (x :: s :: e) :=
    inside_cons.mpr ⟨block_trans hs hx,hes⟩
  obtain ⟨t,ht,hr⟩ := replace_model E p e s
    (he.weaken (fun _ hz => into_model hz)) (into_model hs)
    (fun x hx => unique_up p (hex x hx) (total x hx))
  let q := Form.ex (.both (.mem 0 2) (.flipTwo p))
  have hi : InBlock E a t := by
    apply pull_set q hes ht
    intro y hy
    rw [hr, and_iff_right hy]
    change (∃ x ∈ s, Sat E (model E) p (y :: x :: s :: e)) ↔
      ∃ x, model E x ∧ x ∈ s ∧ Sat E (model E) p (y :: x :: s :: e)
    exact ⟨fun ⟨x,hx,h⟩ => ⟨x,into_model (block_trans hs hx),hx,h⟩,
      fun ⟨x,_,hx,h⟩ => ⟨x,hx,h⟩⟩
  refine ⟨t,hi,?_⟩
  intro y
  have iff_at (hy : InBlock E a y) (x : Z) (hx : x ∈ s) :=
    block_truth (E := E) (a := a) (e := y :: x :: s :: e) p
      (inside_cons.mpr ⟨hy,hex x hx⟩)
  constructor
  · intro h
    have hy := block_trans hi h
    obtain ⟨_,x,hx,hp⟩ := (hr y).mp h
    exact ⟨hy,x,hx,(iff_at hy x hx).mpr hp⟩
  · rintro ⟨hy,x,hx,hp⟩
    exact (hr y).mpr ⟨into_model hy,x,hx,(iff_at hy x hx).mp hp⟩

end
end RoyalCourtWOB.Codes.Ramified
