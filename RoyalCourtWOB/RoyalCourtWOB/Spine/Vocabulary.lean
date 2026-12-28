import RoyalCourtWOB.Spine.Schemas
import RoyalCourtWOB.Spine.GroundSchedule
import RoyalCourtWOB.Spine.SeedCatalog

/-!
The three varying predicates are the coded ground relation, the old
comparison and the sequence records of the matching construction.
Their definability and the forcing theorem for formulas using them
belong to the realization problem. None depends on the evolving class.
-/
namespace RoyalCourtWOB.Codes.Ramified

set_option autoImplicit false
noncomputable section

structure Data where
  rows : Family
  compareOld : BaseRel
  records : Family

/-- The arithmetic test on a proposed witness. All row bits are
recoverable from the witness real. Only finitely many rows require
membership in the family parameter. -/
def witnessReal (k : ℕ) (y : Tape) : Set ℕ :=
  pairRows {k} (rowCode (fun i => vertexCode (y i)))

theorem witnessReal_injective {k l : ℕ} {y v : Tape}
    (h : witnessReal k y = witnessReal l v) : k = l ∧ y = v := by
  obtain ⟨hk,hy⟩ := pairRows_inj h
  have hh := congrArg rowAt hy
  rw [rowAt_code,rowAt_code] at hh
  exact ⟨by simpa using hk, funext (fun i => vertexCode_injective (congrFun hh i))⟩

def rowTest (w x A t : Z) : Prop :=
  ∃ (k : ℕ) (y : Tape) (s z : Set ℕ),
    realCode (witnessReal k y) = w ∧ realCode s = x ∧ realCode z = t ∧
    (∀ i < k, realCode (vertexCode (y i)) ∈ A) ∧
    ∀ n, decodeTable z k n (wordOf s) y

def tailRow (w x : Z) : Prop :=
  ∃ i s : Set ℕ, realCode (pairRows i s) = w ∧ realCode s = x

def restrictionTest (r : BaseRel) (z b : Z) : Prop :=
  ∃ s t, realCode s ∈ b ∧ realCode t ∈ b ∧ r s t ∧ ZFSet.pair (realCode s) (realCode t) = z

def Data.lang (D : Data) : Atoms
  | 0, e => rowTest (slot e 0) (slot e 1) (slot e 2) (slot e 3)
  | 1, e => slot e 0 ∈ familyCode D.rows
  | 2, e => tailRow (slot e 0) (slot e 1)
  | 3, e => restrictionTest D.compareOld (slot e 0) (slot e 1)
  | 4, e => slot e 0 ∈ familyCode D.records
  | _, _ => False

def Data.universeClass (D : Data) := model D.lang

theorem member_real (s : Set ℕ) (A : Family) : realCode s ∈ familyCode A ↔ A s := by
  change readFamily (familyCode A) s ↔ A s
  rw [read_code]

theorem family_inside (E : Atoms) (A : Family) :
    ∀ x ∈ familyCode A, model E x := by
  intro x hx
  obtain ⟨s,_,rfl⟩ := mem_familyCode.mp hx
  exact real_in_model E s

theorem rowTest_iff (E : Atoms) (A : Family) (z : Set ℕ) (x : Z) :
    x ∈ familyCode (projectFamily A (decodeTable z)) ↔
    ∃ w, model E w ∧ rowTest w x (familyCode A) (realCode z) := by
  constructor
  · intro hx
    obtain ⟨s,⟨v,k,y,hs,hy,ht⟩,rfl⟩ := mem_familyCode.mp hx
    subst s
    refine ⟨_,real_in_model E (witnessReal k y),k,y,vertexCode v,z,rfl,rfl,rfl,?_,?_⟩
    · exact fun i hi => (member_real _ _).mpr (hy i hi)
    · rw [word_code]
      exact ht
  · rintro ⟨w,_,k,y,s,t,_,rfl,he,hy,ht⟩
    have htz : t = z := realCode_injective he
    subst t
    exact (member_real _ _).mpr ⟨wordOf s,k,y,code_word s,
      fun i hi => (member_real _ _).mp (hy i hi),ht⟩

namespace Data
variable (D : Data)

theorem table_closed : TableClosed D.universeClass := by
  intro A z ha hz
  have he : Inside (model D.lang) [familyCode A, realCode z] :=
    inside_cons.mpr ⟨ha,inside_cons.mpr ⟨hz,by simp [Inside]⟩⟩
  exact bounded_set _ (.ex (.extra 0)) he (family_inside D.lang _)
    (fun x _ => rowTest_iff D.lang A z x)

theorem fragment : InnerFragment D.universeClass where
  transit := fun _ _ => model_transitive
  reals := real_in_model D.lang
  powerObject := by
    refine ⟨reals,all_reals_in_model D.lang,?_⟩
    intro z
    constructor
    · intro hz
      exact ⟨model_transitive (all_reals_in_model D.lang) hz,ZFSet.mem_powerset.mp hz⟩
    · exact fun h => ZFSet.mem_powerset.mpr h.2
  tables := D.table_closed

theorem complements (A : Family) (ha : D.universeClass (familyCode A)) :
    D.universeClass (familyCode (fun s => ¬ A s)) := by
  have he : Inside (model D.lang) [reals, familyCode A] :=
    inside_cons.mpr ⟨all_reals_in_model D.lang,inside_cons.mpr ⟨ha,by simp [Inside]⟩⟩
  apply bounded_set _ (.both (.mem 0 1) (.neg (.mem 0 2))) he (family_inside D.lang _)
  intro x _
  change x ∈ familyCode (fun s => ¬ A s) ↔ x ∈ reals ∧ x ∉ familyCode A
  constructor
  · intro hx
    obtain ⟨s,hs,rfl⟩ := mem_familyCode.mp hx
    exact ⟨ZFSet.mem_powerset.mpr (realCode_in_omega s),
      fun h => hs ((member_real s A).mp h)⟩
  · rintro ⟨hx,hn⟩
    obtain ⟨s,rfl⟩ := realCode_surj (ZFSet.mem_powerset.mp hx)
    exact (member_real _ _).mpr (fun h => hn ((member_real s A).mpr h))

theorem rows_mem : D.universeClass (familyCode D.rows) :=
  bounded_set _ (.extra 1) (E := D.lang) (e := []) (by simp [Inside])
    (family_inside D.lang _) (fun _ _ => Iff.rfl)

theorem records_mem : D.universeClass (familyCode D.records) :=
  bounded_set _ (.extra 4) (E := D.lang) (e := []) (by simp [Inside])
    (family_inside D.lang _) (fun _ _ => Iff.rfl)

end Data
end
end RoyalCourtWOB.Codes.Ramified
