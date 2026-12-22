import URHConditional.main
import Mathlib.Logic.Equiv.List
import Mathlib.Data.List.OfFn

/-! Countable registry for a whole family. Representatives are complete
original rows. Selection uses only finite observations, never a zero
predicate or the positivity of a grid. -/
set_option autoImplicit false
noncomputable section
namespace URHConditional.S01Core
open scoped Classical

structure EulerData where
  bias : ℕ
  pole : ℕ
  bound : ℕ
  coeff : ℕ → ℝ

def EulerData.toCode (e : EulerData) : Code where
  bias := e.bias
  pole := e.pole
  digit m a := ⌊(m : ℝ)^4 * e.coeff a⌋

def readings (c : Code) (m : ℕ) : List ℤ :=
  List.ofFn (fun i : Fin m => word c m i.val)

def ticket (c : Code) (D m : ℕ) : ℕ :=
  Encodable.encode (D, m, readings c m)

variable {I : Type}

structure Catalogue (I : Type) where
  first : I
  row : I → Code
  cutoff : I → ℕ

namespace Catalogue

def ofEuler (first : I) (data : I → EulerData) : Catalogue I :=
  ⟨first, fun i => (data i).toCode, fun i => (data i).bound⟩

variable (R : Catalogue I)

def represents (k : ℕ) (x : I) : Prop :=
  ∃ m : ℕ, ticket (R.row x) (R.cutoff x) m = k

def pick (k : ℕ) : I :=
  if h : ∃ x, R.represents k x then Classical.choose h else R.first

def registry (k : ℕ) : Code := R.row (R.pick k)

theorem no_extra_rows (k : ℕ) : ∃ x, R.registry k = R.row x :=
  ⟨R.pick k, rfl⟩

theorem reproduces (x : I) (m : ℕ) :
    ∃ k, R.cutoff (R.pick k) = R.cutoff x ∧
      ∀ i : Fin m, word (R.registry k) m i.val = word (R.row x) m i.val := by
  let k := ticket (R.row x) (R.cutoff x) m
  have hex : ∃ y, R.represents k y := ⟨x, m, rfl⟩
  have hrep : R.represents k (R.pick k) := by
    unfold pick
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  obtain ⟨n, hn⟩ := hrep
  have pair :
      (R.cutoff (R.pick k), n, readings (R.registry k) n) =
      (R.cutoff x, m, readings (R.row x) m) :=
    Encodable.encode_injective hn
  obtain ⟨hD, hrest⟩ := Prod.mk.inj pair
  obtain ⟨hnm, hwords⟩ := Prod.mk.inj hrest
  subst n
  have heq : (fun i : Fin m => word (R.registry k) m i.val) =
      (fun i : Fin m => word (R.row x) m i.val) :=
    List.ofFn_injective hwords
  exact ⟨k, hD, fun i => congrFun heq i⟩

theorem covers_grid (x : I) (m : ℕ) :
    ∃ k, R.cutoff (R.pick k) = R.cutoff x ∧
      ∀ i j : Fin m, grid (R.registry k) m i.val j.val =
        grid (R.row x) m i.val j.val := by
  obtain ⟨k, hd, he⟩ := R.reproduces x m
  refine ⟨k, hd, ?_⟩
  intro i j
  unfold grid sample
  rw [he i, he j]

theorem partA_of_all (a : CX_PICK R.row) : PartA R.registry :=
  fun k M => a (R.pick k) M

end Catalogue
end URHConditional.S01Core
end

#print axioms URHConditional.S01Core.Catalogue.covers_grid
#print axioms URHConditional.S01Core.Catalogue.partA_of_all
