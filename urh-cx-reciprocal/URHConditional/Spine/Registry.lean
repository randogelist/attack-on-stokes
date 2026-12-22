import URHConditional.main
import UniversalRH.CanonicalFamily
import Mathlib

/-!
Countable coverage of the original rational grids.
The selection uses the size, cutoff and integer words only.
No row is filtered by a zero test or by the outcome of Pass.
-/

set_option autoImplicit false
noncomputable section

namespace URHConditional.Registry

open TheEndOfRH LanglandsAssembly

/-- A real Euler coefficient table before rounding. -/
structure Row where
  degree : ℕ
  bias : ℕ
  pole : ℕ
  coeff : ℕ → ℝ

def Row.code (x : Row) : Code where
  bias := x.bias
  pole := x.pole
  digit := fun m n => ⌊(m : ℝ)^4 * x.coeff n⌋

def Row.cutoff (x : Row) : ℕ := max 2 x.degree

/-- Padding is the genuine rational zeta row. -/
def zeta : Row where
  degree := 1
  bias := 60
  pole := 1
  coeff := fun n => ArithmeticFunction.vonMangoldt n

/-- All primitive characters, including conductor one. -/
def dirichlet (D : PrimitiveDirichletFactor) : Row :=
  letI : NeZero D.modulus := D.nonzero
  { degree := 1
    bias := 12 * (5 + ⌈Real.log (D.modulus : ℝ)⌉₊)
    pole := if D.modulus = 1 then 1 else 0
    coeff := fun n => (D.character (n : ZMod D.modulus)).re *
      ArithmeticFunction.vonMangoldt n }

/-- The multiplicity of each prime ideal norm. Only norms at least two
are used. -/
def primeCount (K : Type) [Field K] [NumberField K] (r : ℕ) : ℕ :=
  Nat.card {P : Ideal (NumberField.RingOfIntegers K) //
    P.IsPrime ∧ Ideal.absNorm P = r}

def fieldRow (K : Type) [Field K] [NumberField K] : Row where
  degree := Module.finrank ℚ K
  bias := 12 * (2 + 3 * Module.finrank ℚ K +
    ⌈Real.log ((NumberField.discr K).natAbs : ℝ)⌉₊)
  pole := 1
  coeff := fun n => ∑ r ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc 1 n,
    if r^k = n then (primeCount K r : ℝ) * Real.log (r : ℝ) else 0

/-- Extract a number field strictly from the literal continuation witness. -/
def dedekind (L : LiteralDedekindValue) : Row :=
  let K := Classical.choose L.property
  let hK := Classical.choose_spec L.property
  let inst := Classical.choose hK
  let nf := Classical.choose (Classical.choose_spec hK)
  @fieldRow K inst nf

/-- Finite local factors after removal of vertical pole twists.
Validity and identification with each represented object are separate. -/
structure Euler where
  degree : ℕ
  conductor : ℕ
  pole : ℕ
  shifts : Fin degree → ℂ
  root : ℕ → Fin degree → ℂ

def Euler.row (E : Euler) : Row where
  degree := E.degree
  bias := 12 * (1 + E.degree + E.pole + ⌈Real.log (E.conductor : ℝ)⌉₊ +
    ∑ i : Fin E.degree, ⌈Real.log (2 + ‖E.shifts i‖)⌉₊)
  pole := E.pole
  coeff := fun n => ∑ p ∈ Finset.Icc 2 n, if p.Prime then
    ∑ k ∈ Finset.Icc 1 n, if p^k = n then
      Real.log (p : ℝ) * (∑ i : Fin E.degree, (E.root p i)^k).re
    else 0
  else 0

/-- These four pieces of arithmetic data do not follow from the abstract
marked-family type. They carry no positivity premise. -/
structure Providers (F : RHFamilyData) where
  grand : F.grand.Datum → Euler
  hecke : F.hecke.Object → Euler
  finiteHecke : F.finiteHecke.Object → Euler
  motivic : F.motivic.Object → Euler

/-- This update agrees with the project's selection of the Dedekind carrier.
The represented context is a parameter, without a family-data axiom here. -/
def families (F : RHFamilyData) : RHFamilyData :=
  { F with dedekind := literalDedekindFamily }

def family (F : RHFamilyData) : UniversalCompletedLFamily :=
  canonicalDownwardFamily literalDirichletFamily (families F)

def sector {F : RHFamilyData} (P : Providers F) :
    (t : DownwardFamilyTag) →
    (downwardTagFamily literalDirichletFamily (families F) t).Object → Row
  | .original, D => dirichlet D
  | .grand, X => (P.grand X).row
  | .generalHecke, X => (P.hecke X).row
  | .representedDedekind, L => dedekind L
  | .literalDedekind, L => dedekind L
  | .finiteHecke, X => (P.finiteHecke X).row
  | .dirichlet, D => dirichlet D
  | .motivic, X => (P.motivic X).row

def objectRow {F : RHFamilyData} (P : Providers F) (x : (family F).Object) : Row :=
  sector P x.1 x.2

/-- One complete finite grid is determined by this packet. -/
def packet (x : Row) (m : ℕ) : ℕ × ℕ × List ℤ :=
  (m, x.cutoff, (List.range m).map (word x.code m))

def key (x : Row) (m : ℕ) : ℕ := Encodable.encode (packet x m)

private theorem map_agree (f g : ℕ → ℤ) (l : List ℕ)
    (h : l.map f = l.map g) : ∀ i ∈ l, f i = g i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.cons.injEq] at h
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h.1
    · exact ih h.2 i hi

theorem same_key {x y : Row} {m n : ℕ} (e : key x m = key y n) :
    m = n ∧ x.cutoff = y.cutoff ∧
      ∀ i : Fin m, word x.code m i.val = word y.code m i.val := by
  have hp : packet x m = packet y n := Encodable.encode_injective e
  have hm : m = n := congrArg Prod.fst hp
  subst n
  refine ⟨rfl, congrArg (fun p => p.2.1) hp, ?_⟩
  intro i
  exact map_agree (word x.code m) (word y.code m) (List.range m)
    (congrArg (fun p => p.2.2) hp) i.val (List.mem_range.mpr i.isLt)

theorem pass_transfer {a b : Code} {m : ℕ}
    (h : ∀ i : Fin m, word a m i.val = word b m i.val) (p : Pass a m) :
    Pass b m := by
  obtain ⟨hm, L, D, l, u, d, eq⟩ := p
  refine ⟨hm, L, D, l, u, d, ?_⟩
  intro i j
  rw [← eq i j]
  simp only [grid, sample, h i, h j]

variable {α : Type}

/-- Codes for realized packets select actual source rows. Unused indices
repeat an independently specified row of the same family. -/
def representative (R : α → Row) (base : α) (u : ℕ) : α := by
  classical
  exact if h : ∃ x : α, ∃ m : ℕ, key (R x) m = u then Classical.choose h else base

def rows (R : α → Row) (base : α) (u : ℕ) : Row := R (representative R base u)

def codes (R : α → Row) (base : α) (u : ℕ) : Code := (rows R base u).code

theorem finite_coverage (R : α → Row) (base x : α) (m : ℕ) :
    ∃ u : ℕ, (rows R base u).cutoff = (R x).cutoff ∧
      (∀ i : Fin m, word (codes R base u) m i.val = word (R x).code m i.val) ∧
      (Pass (codes R base u) m ↔ Pass (R x).code m) := by
  let u := key (R x) m
  have hit : ∃ y : α, ∃ n : ℕ, key (R y) n = u := ⟨x, m, rfl⟩
  have h : ∃ n : ℕ, key (rows R base u) n = u := by
    unfold rows representative
    rw [dif_pos hit]
    exact Classical.choose_spec hit
  obtain ⟨n, hn⟩ := h
  obtain ⟨he, hc, hw⟩ := same_key (x := rows R base u) (y := R x) (m := n) (n := m) hn
  subst n
  exact ⟨u, hc, hw, pass_transfer hw, pass_transfer (fun i => (hw i).symm)⟩

def AllEligible (R : α → Row) : Prop :=
  ∀ x m, (R x).cutoff ≤ m → Pass (R x).code m

def Cofinal (x : Row) : Prop := ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ Pass x.code m

/-- This is the matrix comparison obligation, independent of selection. -/
def Descent (R : α → Row) : Prop :=
  ∀ x, Cofinal (R x) → ∀ m, (R x).cutoff ≤ m → Pass (R x).code m

theorem eligible_iff (R : α → Row) (base : α) :
    AllEligible (rows R base) ↔ AllEligible R := by
  constructor
  · intro h x m hm
    obtain ⟨u, hc, _, hp⟩ := finite_coverage R base x m
    exact hp.mp (h u m (le_trans (le_of_eq hc) hm))
  · intro h u
    exact h (representative R base u)

theorem partA_of_eligible (R : α → Row) (base : α) (h : AllEligible R) :
    PartA (codes R base) := by
  intro u M
  let x := representative R base u
  exact ⟨max M (R x).cutoff, le_max_left _ _, h x _ (le_max_right _ _)⟩

theorem partA_iff (R : α → Row) (base : α) (hd : Descent R) :
    PartA (codes R base) ↔ AllEligible R := by
  constructor
  · intro h
    apply (eligible_iff R base).mp
    intro u
    exact hd (representative R base u) (h u)
  · exact partA_of_eligible R base

/-- A genuine zeta anchor avoids a nonemptiness assumption on the object type. -/
def source {F : RHFamilyData} (P : Providers F) : Option (family F).Object → Row
  | none => zeta
  | some x => objectRow P x

/-- Keep the rational zeta test at a fixed index, independently of selection. -/
def full {F : RHFamilyData} (P : Providers F) : ℕ → Code
  | 0 => zeta.code
  | u + 1 => codes (source P) none u

theorem full_coverage {F : RHFamilyData} (P : Providers F)
    (x : (family F).Object) (m : ℕ) :
    ∃ u : ℕ, Pass (full P u) m ↔ Pass (objectRow P x).code m := by
  obtain ⟨u, _, _, hp⟩ := finite_coverage (source P) none (some x) m
  exact ⟨u + 1, hp⟩

theorem zeta_necessary {F : RHFamilyData} (P : Providers F)
    (h : PartA (full P)) : Cofinal zeta := h 0

theorem full_of_eligible {F : RHFamilyData} (P : Providers F)
    (h : AllEligible (source P)) : PartA (full P) := by
  intro u
  cases u with
  | zero =>
    intro M
    exact ⟨max M zeta.cutoff, le_max_left _ _, h none _ (le_max_right M zeta.cutoff)⟩
  | succ u => exact partA_of_eligible (source P) none h u

theorem full_iff {F : RHFamilyData} (P : Providers F) (hd : Descent (source P)) :
    PartA (full P) ↔ AllEligible (source P) := by
  constructor
  · intro h
    exact (partA_iff (source P) none hd).mp (fun u => h (u + 1))
  · exact full_of_eligible P

end URHConditional.Registry
end

#print axioms URHConditional.Registry.full
#print axioms URHConditional.Registry.full_coverage
#print axioms URHConditional.Registry.eligible_iff
#print axioms URHConditional.Registry.partA_of_eligible
#print axioms URHConditional.Registry.full_of_eligible
#print axioms URHConditional.Registry.full_iff
#print axioms URHConditional.Registry.zeta_necessary
