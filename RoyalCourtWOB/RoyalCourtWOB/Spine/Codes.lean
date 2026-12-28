import RoyalCourtWOB.Spine.Basic

/-!
A concrete fragment of the membership language. Work with actual Mathlib
sets and the von Neumann numerals. The external class predicate M need not
contain every set of reals. The intended application shares all reals.
-/
namespace RoyalCourtWOB
namespace Codes

set_option autoImplicit false
noncomputable section

abbrev Z := ZFSet.{0}

def numeral : ℕ → Z
  | 0 => ∅
  | n + 1 => insert (numeral n) (numeral n)

theorem numeral_lt {i j : ℕ} (h : i < j) : numeral i ∈ numeral j := by
  induction j with
  | zero => omega
  | succ j ih =>
    change numeral i ∈ insert (numeral j) (numeral j)
    by_cases hij : i = j
    · subst i
      exact ZFSet.mem_insert _ _
    · exact ZFSet.mem_insert_of_mem _ (ih (by omega))

theorem numeral_injective : Function.Injective numeral := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · have hm := numeral_lt hij
    rw [h] at hm
    exact (ZFSet.mem_irrefl _ hm).elim
  · exact hij
  · have hm := numeral_lt hij
    rw [h] at hm
    exact (ZFSet.mem_irrefl _ hm).elim

def omegaSet : Z := ZFSet.range numeral

theorem numeral_mk (n : ℕ) : numeral n = ZFSet.mk (PSet.ofNat n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun z : Z => insert z z) ih

/-- Anchor the object language to Mathlib's native von Neumann omega. -/
theorem omegaSet_eq_native : omegaSet = ZFSet.omega := by
  apply ZFSet.ext
  intro x
  change x ∈ ZFSet.range numeral ↔ x ∈ ZFSet.omega
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => exact ZFSet.omega_zero
    | succ n ih => exact ZFSet.omega_succ ih
  · intro hx
    rw [← ZFSet.mk_out x] at hx ⊢
    change ZFSet.mk x.out ∈ ZFSet.mk PSet.omega at hx
    obtain ⟨⟨n⟩, hn⟩ := PSet.mem_def.mp (ZFSet.mk_mem_iff.mp hx)
    exact ⟨n, (numeral_mk n).trans (ZFSet.sound hn).symm⟩

def realCode (s : Set ℕ) : Z := ZFSet.range (fun n : s => numeral n.1)

theorem mem_realCode {s : Set ℕ} {x : Z} :
    x ∈ realCode s ↔ ∃ n ∈ s, numeral n = x := by
  unfold realCode
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n.1, n.2, hn⟩
  · rintro ⟨n, hn, h⟩
    exact ⟨⟨n, hn⟩, h⟩

theorem numeral_mem {n : ℕ} {s : Set ℕ} : numeral n ∈ realCode s ↔ n ∈ s := by
  rw [mem_realCode]
  constructor
  · rintro ⟨m, hm, he⟩
    have h := numeral_injective he
    subst m
    exact hm
  · exact fun hn => ⟨n, hn, rfl⟩

theorem realCode_injective : Function.Injective realCode := by
  intro s t h
  apply Set.ext
  intro n
  rw [← numeral_mem, h, numeral_mem]

theorem realCode_subset {s t : Set ℕ} : realCode s ⊆ realCode t ↔ s ⊆ t := by
  constructor
  · intro h n hn
    exact numeral_mem.mp (h (numeral_mem.mpr hn))
  · intro h x hx
    obtain ⟨n, hn, hnx⟩ := mem_realCode.mp hx
    exact mem_realCode.mpr ⟨n, h hn, hnx⟩

theorem realCode_in_omega (s : Set ℕ) : realCode s ⊆ omegaSet := by
  intro x hx
  obtain ⟨n, _, hn⟩ := mem_realCode.mp hx
  exact ZFSet.mem_range.mpr ⟨n, hn⟩

theorem realCode_surj {x : Z} (h : x ⊆ omegaSet) :
    ∃ s : Set ℕ, realCode s = x := by
  refine ⟨{n | numeral n ∈ x}, ZFSet.ext ?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨n, hn, hny⟩ := mem_realCode.mp hy
    subst y
    exact hn
  · intro hy
    have hm : y ∈ ZFSet.range numeral := h hy
    obtain ⟨n, hn⟩ := ZFSet.mem_range.mp hm
    subst y
    exact numeral_mem.mpr hy

def familyCode (F : Family) : Z :=
  ZFSet.range (fun s : {s : Set ℕ // F s} => realCode s.1)

def readFamily (X : Z) : Family := fun s => realCode s ∈ X

def FamilyObject (X : Z) : Prop := X ⊆ ZFSet.powerset omegaSet

theorem mem_familyCode {F : Family} {x : Z} :
    x ∈ familyCode F ↔ ∃ s, F s ∧ realCode s = x := by
  unfold familyCode
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s.1, s.2, hs⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨⟨s, hs⟩, h⟩

theorem read_code (F : Family) : readFamily (familyCode F) = F := by
  funext s
  apply propext
  change realCode s ∈ familyCode F ↔ F s
  rw [mem_familyCode]
  constructor
  · rintro ⟨t, ht, he⟩
    have h := realCode_injective he
    subst t
    exact ht
  · exact fun hs => ⟨s, hs, rfl⟩

theorem coded_object (F : Family) : FamilyObject (familyCode F) := by
  intro x hx
  obtain ⟨s, _, hs⟩ := mem_familyCode.mp hx
  subst x
  exact ZFSet.mem_powerset.mpr (realCode_in_omega s)

theorem code_read {X : Z} (h : FamilyObject X) : familyCode (readFamily X) = X := by
  apply ZFSet.ext
  intro x
  rw [mem_familyCode]
  constructor
  · rintro ⟨s, hs, he⟩
    subst x
    exact hs
  · intro hx
    obtain ⟨s, he⟩ := realCode_surj (ZFSet.mem_powerset.mp (h hx))
    subst x
    exact ⟨s, hx, rfl⟩

theorem code_subset {F U : Family} :
    familyCode F ⊆ familyCode U ↔ ExtendsFamily F U := by
  constructor
  · intro h s hs
    have hm : realCode s ∈ familyCode U := h (mem_familyCode.mpr ⟨s, hs, rfl⟩)
    change readFamily (familyCode U) s at hm
    rw [read_code] at hm
    exact hm
  · intro h x hx
    obtain ⟨s, hs, he⟩ := mem_familyCode.mp hx
    exact mem_familyCode.mpr ⟨s, h s hs, he⟩

def orderCode (B : Family) (r : BaseRel) : Z :=
  ZFSet.range (fun p : {p : Set ℕ × Set ℕ // B p.1 ∧ B p.2 ∧ r p.1 p.2} =>
    ZFSet.pair (realCode p.1.1) (realCode p.1.2))

theorem mem_order {B : Family} {r : BaseRel} {x y : Z} :
    ZFSet.pair x y ∈ orderCode B r ↔
      ∃ s t, B s ∧ B t ∧ r s t ∧ realCode s = x ∧ realCode t = y := by
  unfold orderCode
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨p, hp⟩
    have he := ZFSet.pair_inj.mp hp
    exact ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2, he.1, he.2⟩
  · rintro ⟨s, t, hs, ht, hr, h₁, h₂⟩
    exact ⟨⟨(s,t), hs, ht, hr⟩, ZFSet.pair_inj.mpr ⟨h₁,h₂⟩⟩

def vertexCode (x : Vertex) : Set ℕ := {n | x n = true}

def colorCode (c : Vertex → Prop) : Z :=
  familyCode (fun s => ∃ x, c x ∧ vertexCode x = s)

theorem vertexCode_injective : Function.Injective vertexCode := by
  intro x y he
  funext n
  have hit : x n = true ↔ y n = true := by
    change n ∈ vertexCode x ↔ n ∈ vertexCode y
    rw [he]
  cases hx : x n <;> cases hy : y n <;> simp [hx, hy] at hit ⊢

theorem read_colorCode (c : Vertex → Prop) (x : Vertex) :
    realCode (vertexCode x) ∈ colorCode c ↔ c x := by
  change readFamily (familyCode (fun s => ∃ v, c v ∧ vertexCode v = s)) (vertexCode x) ↔ c x
  rw [read_code]
  constructor
  · rintro ⟨v, hv, he⟩
    have hvx := vertexCode_injective he
    subst v
    exact hv
  · exact fun h => ⟨x, h, rfl⟩

def house (M : Z → Prop) : House where
  family F := M (familyCode F)
  order B r := M (orderCode B r)
  color c := M (colorCode c)

end
end Codes
end RoyalCourtWOB
