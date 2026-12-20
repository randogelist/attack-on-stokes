import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Conductor
import Mathlib.Data.Nat.Prime.Infinite

/-!
# WX-03. Section 37.1 for individually labelled Dirichlet functions

Give each label a field of a different degree. We can do this inside
cyclotomic fields, using multiples of the conductor. The fields are
distinguishable on the open strip. The auxiliary reading below uses the
label's function on its assigned strip and the literal reading elsewhere.
The stronger literal identity has its own criterion in URHWX03Conductor.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open TheEndOfRH DirichletCharacter
open scoped Classical

structure Assignment where
  level : Label → ℕ
  nz : ∀ a, NeZero (level a)
  divides : ∀ a, a.core.modulus ∣ level a
  degrees : Function.Injective (fun a => (level a).totient)

namespace Assignment

private theorem larger (a : Label) (b : ℕ) :
    ∃ n : ℕ, NeZero n ∧ a.core.modulus ∣ n ∧ b < n.totient := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (b + 2)
  have hn : a.core.modulus * p ≠ 0 := mul_ne_zero a.core.nonzero.out hprime.ne_zero
  refine ⟨a.core.modulus * p, ⟨hn⟩, dvd_mul_right _ _, ?_⟩
  have hd : p.totient ∣ (a.core.modulus * p).totient :=
    Nat.totient_dvd_of_dvd (dvd_mul_left _ _)
  refine lt_of_lt_of_le ?_ (Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)) hd)
  rw [Nat.totient_prime hprime]
  omega

private def levels (a : ℕ → Label) : ℕ → ℕ
  | 0 => (larger (a 0) 0).choose
  | k + 1 => (larger (a (k + 1)) (levels a k).totient).choose

/-- Only the labels need to be counted. Many objects may have one
label, and the object type may be empty or uncountable. -/
def build : Assignment := by
  letI : Nonempty Label := ⟨⟨1, inferInstance, 1⟩⟩
  let a := (exists_surjective_nat Label).choose
  have ha : Function.Surjective a := (exists_surjective_nat Label).choose_spec
  let j := Function.surjInv ha
  have hs : StrictMono (fun k => (levels a k).totient) :=
    strictMono_nat_of_lt_succ fun k => (larger (a (k + 1)) (levels a k).totient).choose_spec.2.2
  have h (k : ℕ) : NeZero (levels a k) ∧ (a k).core.modulus ∣ levels a k := by
    cases k with
    | zero =>
      have h0 := (larger (a 0) 0).choose_spec
      exact ⟨h0.1, h0.2.1⟩
    | succ k =>
      have hk := (larger (a (k + 1)) (levels a k).totient).choose_spec
      exact ⟨hk.1, hk.2.1⟩
  refine ⟨fun u => levels a (j u), fun u => (h (j u)).1, fun u => ?_,
    hs.injective.comp (Function.injective_surjInv ha)⟩
  have hu := (h (j u)).2
  rw [show a (j u) = u from Function.surjInv_eq ha u] at hu
  exact hu

variable (S : Assignment)

def field (a : Label) : LiteralDedekindValue :=
  (@Cyclotomic.continuation (S.level a) (S.nz a)).toLiteralValue

theorem separate {a b : Label}
    (h : ∀ s, InCriticalStrip s → (S.field a).val s = (S.field b).val s) : a = b := by
  let _ : NeZero (S.level a) := S.nz a
  let _ : NeZero (S.level b) := S.nz b
  exact S.degrees (Cyclotomic.degree_eq (S.level a) (S.level b) h)

theorem field_injective : Function.Injective S.field := fun _ _ he =>
  S.separate fun s _ => congrArg (fun d : LiteralDedekindValue => d.val s) he

/-- The extension is fixed across all zeros, including for a presentation
with missing Euler factors. Its factor list here is the arithmetic list. -/
theorem covers (a : Label) {s : ℂ} (hs : InCriticalStrip s) (hz : a.value s = 0) :
    (S.field a).val s = 0 := by
  let _ : NeZero (S.level a) := S.nz a
  let _ : NeZero a.core.modulus := a.core.nonzero
  have ho : WX01.OmitsFactors a.value a.core.value := by
    refine ⟨a.q.primeFactors, id, fun p => a.χ.primitiveCharacter p, ?_,
      fun s hs => a.decompose (strip_avoids_pole hs)⟩
    exact fun p hp => ⟨(Nat.prime_of_mem_primeFactors hp).one_lt, a.χ.primitiveCharacter.norm_le_one p⟩
  obtain ⟨v, hv⟩ := ho.recover hs
  change (∏ χ : DirichletCharacter ℂ (S.level a), (Cyclotomic.factor χ).value s) = 0
  have he : Cyclotomic.factor (changeLevel (S.divides a) a.core.character) = a.core :=
    (Cyclotomic.factor_raise (S.divides a) a.core.character).trans (Cyclotomic.factor_self a.core)
  refine Finset.prod_eq_zero (Finset.mem_univ (changeLevel (S.divides a) a.core.character)) ?_
  exact (congrArg (fun D : PrimitiveDirichletFactor => D.value s) he).trans
    (hv.trans (by rw [hz, mul_zero]))

variable {H : StripLFamily} (M : DirichletModel H)

def reading (d : LiteralDedekindValue) (s : ℂ) : ℂ :=
  if h : ∃ L, S.field (M.label L) = d then
    if InCriticalStrip s then (M.label h.choose).value s else d.val s
  else d.val s

theorem assigned (L : H.Object) {s : ℂ} (hs : InCriticalStrip s) :
    S.reading M (S.field (M.label L)) s = H.value L s := by
  have h : ∃ A, S.field (M.label A) = S.field (M.label L) := ⟨L, rfl⟩
  rw [reading, dif_pos h, if_pos hs, S.field_injective h.choose_spec]
  exact (M.value L hs).symm

theorem outside (d : LiteralDedekindValue) (s : ℂ)
    (h : (¬ ∃ L, S.field (M.label L) = d) ∨ ¬ InCriticalStrip s) :
    S.reading M d s = d.val s := by
  rcases h with h | h <;> simp [reading, h]

/-- Exact record with one selected slot. Its zero implication comes
from the larger arithmetic product in covers. -/
def record : FiniteHeckeDedekindProduct literalDedekindFamily H where
  extension := fun L => S.field (M.label L)
  dedekindValue := S.reading M
  count := fun _ => 1
  factor := fun L _ => L
  contains := fun _ => ⟨0, rfl⟩
  product_identity := by
    intro L s hs
    rw [Fin.prod_univ_one]
    exact S.assigned M L hs
  zero_readout := by
    intro d s hs hz
    change LiteralDedekindValue at d
    change S.reading M d s = 0 at hz
    refine ⟨hs, ?_⟩
    by_cases h : ∃ L, S.field (M.label L) = d
    · obtain ⟨L, rfl⟩ := h
      rw [S.assigned M L hs, M.value L hs] at hz
      exact S.covers (M.label L) hs hz
    · rwa [S.outside M d s (Or.inl h)] at hz

end Assignment

namespace DirichletModel

variable {H : StripLFamily} (M : DirichletModel H)

def record : FiniteHeckeDedekindProduct literalDedekindFamily H :=
  Assignment.build.record M

include M in
theorem record_cover : ZeroCover H.marked (dedekindMarked literalDedekindFamily) :=
  finiteHecke_zero_cover M.record

end DirichletModel

end Secondgen.Admission.OddURH.WX03

end
