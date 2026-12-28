import RoyalCourtWOB.Spine.Table

/-! Ramified definability over the reals with fixed extra predicates. -/
namespace RoyalCourtWOB.Codes.Ramified

set_option autoImplicit false
noncomputable section

abbrev StageOrd := Ordinal.{0}
abbrev Atoms := ℕ → List Z → Prop

inductive Form : Type
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | extra (k : ℕ)
  | neg (p : Form)
  | both (p q : Form)
  | ex (p : Form)
  | flipTwo (p : Form)
  | omitSecond (p : Form)
  | same (p q : Form)

def removeSecond : List Z → List Z
  | x :: _ :: e => x :: e
  | e => e

def interchange : List Z → List Z
  | x :: y :: e => y :: x :: e
  | e => e

def slot (e : List Z) (i : ℕ) : Z := e.getD i ∅

def Sat (E : Atoms) (D : Z → Prop) : Form → List Z → Prop
  | .eq i j, e => slot e i = slot e j
  | .mem i j, e => slot e i ∈ slot e j
  | .extra k, e => E k e
  | .neg p, e => ¬ Sat E D p e
  | .both p q, e => Sat E D p e ∧ Sat E D q e
  | .ex p, e => ∃ x, D x ∧ Sat E D p (x :: e)
  | .flipTwo p, e => Sat E D p (interchange e)
  | .omitSecond p, e => Sat E D p (removeSecond e)
  | .same p q, e => (Sat E D p e ↔ Sat E D q e)

def Inside (D : Z → Prop) (e : List Z) : Prop := ∀ x ∈ e, D x

theorem inside_cons {D : Z → Prop} {x : Z} {e : List Z} :
    Inside D (x :: e) ↔ D x ∧ Inside D e := by
  simp [Inside]

theorem Inside.weaken {D H : Z → Prop} {e : List Z} (he : Inside D e)
    (h : ∀ x, D x → H x) : Inside H e := fun x hx => h x (he x hx)

theorem Inside.interchange_mem {D : Z → Prop} {e : List Z} (he : Inside D e) :
    Inside D (interchange e) := by
  match e with
  | [] => exact he
  | [_] => exact he
  | x :: y :: t =>
    obtain ⟨hx,h⟩ := inside_cons.mp he
    obtain ⟨hy,ht⟩ := inside_cons.mp h
    exact inside_cons.mpr ⟨hy,inside_cons.mpr ⟨hx,ht⟩⟩

theorem Inside.remove_mem {D : Z → Prop} {e : List Z} (he : Inside D e) :
    Inside D (removeSecond e) := by
  match e with
  | [] => exact he
  | [_] => exact he
  | x :: y :: t =>
    obtain ⟨hx,h⟩ := inside_cons.mp he
    exact inside_cons.mpr ⟨hx,(inside_cons.mp h).2⟩

def domain (x : Z) : Z → Prop := fun y => y ∈ x

def reals : Z := ZFSet.powerset omegaSet

theorem omega_transitive : ZFSet.IsTransitive omegaSet := by
  have hn : ∀ n, numeral n ⊆ omegaSet := by
    intro n
    induction n with
    | zero => exact ZFSet.empty_subset _
    | succ n ih =>
      intro y hy
      rcases ZFSet.mem_insert_iff.mp hy with rfl | hm
      · exact ZFSet.mem_range.mpr ⟨n,rfl⟩
      · exact ih hm
  intro x hx
  obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hx
  exact hn n

theorem reals_transitive : ZFSet.IsTransitive reals :=
  omega_transitive.powerset

def slice (E : Atoms) (s : Z) (p : Form) (e : List Z) : Z :=
  ZFSet.sep (fun x => Sat E (domain s) p (x :: e)) s

def nextSet (E : Atoms) (s : Z) : Z :=
  ZFSet.sep (fun x => ∃ p e, Inside (domain s) e ∧ slice E s p e = x)
    (ZFSet.powerset s)

theorem slice_mem {E : Atoms} {s : Z} (p : Form) {e : List Z}
    (h : Inside (domain s) e) : slice E s p e ∈ nextSet E s :=
  ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset, p,e,h,rfl⟩

def level (E : Atoms) (o : StageOrd) : Z :=
  reals ∪ ZFSet.iUnion (fun a : Set.Iio o => nextSet E (level E a.val))
termination_by o
decreasing_by exact a.property

def model (E : Atoms) : Z → Prop := fun x => ∃ o, x ∈ level E o

variable {E : Atoms} {a b : StageOrd} {x y : Z}

theorem mem_level :
    x ∈ level E b ↔ x ∈ reals ∨ ∃ a < b, x ∈ nextSet E (level E a) := by
  rw [level, ZFSet.mem_union, ZFSet.mem_iUnion]
  constructor
  · rintro (h | ⟨i,hi⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i.val,i.property,hi⟩
  · rintro (h | ⟨i,hi,hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨i,hi⟩,hx⟩

theorem level_mono (h : a ≤ b) : level E a ⊆ level E b := by
  intro z hz
  apply mem_level.mpr
  rcases mem_level.mp hz with hr | ⟨i,hi,hu⟩
  · exact Or.inl hr
  · exact Or.inr ⟨i, lt_of_lt_of_le hi h,hu⟩

theorem level_transitive (E : Atoms) (b : StageOrd) : ZFSet.IsTransitive (level E b) := by
  intro z hz w hw
  rcases mem_level.mp hz with hr | ⟨i,hi,hu⟩
  · exact mem_level.mpr (Or.inl (reals_transitive z hr hw))
  · have hs : z ⊆ level E i := ZFSet.mem_powerset.mp (ZFSet.mem_sep.mp hu).1
    exact level_mono hi.le (hs hw)

theorem model_transitive (hx : model E x) (hy : y ∈ x) : model E y := by
  obtain ⟨o,ho⟩ := hx
  exact ⟨o,level_transitive E o x ho hy⟩

theorem real_in_level (E : Atoms) (s : Set ℕ) (o : StageOrd) : realCode s ∈ level E o :=
  mem_level.mpr (Or.inl (ZFSet.mem_powerset.mpr (realCode_in_omega s)))

theorem real_in_model (E : Atoms) (s : Set ℕ) : model E (realCode s) :=
  ⟨0,real_in_level E s 0⟩

theorem slice_in_model (E : Atoms) (a : StageOrd) (p : Form) {e : List Z}
    (he : Inside (domain (level E a)) e) : model E (slice E (level E a) p e) :=
  ⟨a + 1, mem_level.mpr (Or.inr ⟨a, by simp, slice_mem p he⟩)⟩

theorem stage_inside (E : Atoms) (a : StageOrd) : model E (level E a) := by
  have h : slice E (level E a) (.eq 0 0) [] = level E a := by
    apply ZFSet.ext
    intro z
    rw [slice, ZFSet.mem_sep]
    exact ⟨And.left,fun hz => ⟨hz,rfl⟩⟩
  rw [← h]
  exact slice_in_model E a _ (by simp [Inside])

theorem level_zero (E : Atoms) : level E 0 = reals := by
  apply ZFSet.ext
  intro z
  rw [mem_level]
  simp

theorem all_reals_in_model (E : Atoms) : model E reals := by
  rw [← level_zero E]
  exact stage_inside E 0

end
end RoyalCourtWOB.Codes.Ramified
