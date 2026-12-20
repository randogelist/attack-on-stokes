import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Capture

/-!
# WX-03. A finite list criterion with no proposed target field

Lift to any common positive level. The proposed slots must be full at
their original moduli. The lifts must occur once each and form a
nonempty set closed under quotients. The test only compares characters
from the list and their quotients.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.Descent

open TheEndOfRH
open scoped Classical

variable {k n : ℕ} [NeZero n] (A : Fin k → Label) (ha : ∀ i, (A i).q ∣ n)

def lifted (i : Fin k) : DirichletCharacter ℂ n := (A i).raise (ha i)

private theorem pair (i : Fin k) : Cyclotomic.factor (lifted A ha i) = (A i).core := by
  let _ : NeZero (A i).q := (A i).nz
  exact Cyclotomic.factor_raise (ha i) (A i).χ

theorem passes_iff (X : Subgroup (DirichletCharacter ℂ n)) :
    Abelian.Passes X A ↔ (∀ i, (A i).Full) ∧ Function.Injective (lifted A ha) ∧
      Set.range (lifted A ha) = (X : Set (DirichletCharacter ℂ n)) := by
  constructor
  · rintro ⟨⟨e, he⟩, hf⟩
    have hh (ψ : X) : lifted A ha (e ψ) = ψ.val :=
      Cyclotomic.factor_injective n ((pair A ha (e ψ)).trans (he ψ))
    refine ⟨hf, ?_, ?_⟩
    · intro i j hij
      obtain ⟨x, rfl⟩ := e.surjective i
      obtain ⟨y, rfl⟩ := e.surjective j
      rw [hh, hh] at hij
      exact congrArg e (Subtype.ext hij)
    · apply Set.ext
      intro ψ
      constructor
      · rintro ⟨i, rfl⟩
        obtain ⟨x, rfl⟩ := e.surjective i
        rw [hh]
        exact x.property
      · intro hψ
        exact ⟨e ⟨ψ, hψ⟩, hh _⟩
  · rintro ⟨hf, hi, he⟩
    have hm (i : Fin k) : lifted A ha i ∈ X := by
      change lifted A ha i ∈ (X : Set (DirichletCharacter ℂ n))
      rw [← he]
      exact Set.mem_range_self i
    let b : Fin k → X := fun i => ⟨lifted A ha i, hm i⟩
    have hb : Function.Bijective b := by
      constructor
      · exact fun _ _ h => hi (congrArg Subtype.val h)
      · intro x
        have hx : x.val ∈ Set.range (lifted A ha) := by rw [he]; exact x.property
        obtain ⟨i, hi⟩ := hx
        exact ⟨i, Subtype.ext hi⟩
    let e := Equiv.ofBijective b hb
    refine ⟨⟨e.symm, fun ψ => ?_⟩, hf⟩
    have hψ : lifted A ha (e.symm ψ) = ψ.val := congrArg Subtype.val (e.apply_symm_apply ψ)
    rw [← pair A ha, hψ]

def Table : Prop :=
  0 < k ∧ (∀ i, (A i).Full) ∧ Function.Injective (lifted A ha) ∧
    ∀ i j, ∃ l, lifted A ha l = lifted A ha i * (lifted A ha j)⁻¹

theorem table_iff :
    (∃ d : LiteralDedekindValue, Matches A d.val) ↔ Table A ha := by
  rw [exists_iff_subgroup A ha]
  constructor
  · rintro ⟨X, hX⟩
    obtain ⟨hf, hi, he⟩ := (passes_iff A ha X).mp hX
    have hm (i : Fin k) : lifted A ha i ∈ X := by
      change lifted A ha i ∈ (X : Set (DirichletCharacter ℂ n))
      rw [← he]
      exact Set.mem_range_self i
    have hone : (1 : DirichletCharacter ℂ n) ∈ Set.range (lifted A ha) := by
      rw [he]
      exact X.one_mem
    obtain ⟨i, _⟩ := hone
    refine ⟨Nat.zero_lt_of_lt i.isLt, hf, hi, fun j l => ?_⟩
    change lifted A ha j * (lifted A ha l)⁻¹ ∈ Set.range (lifted A ha)
    rw [he]
    exact X.mul_mem (hm j) (X.inv_mem (hm l))
  · rintro ⟨hk, hf, hi, hq⟩
    have hn : (Set.range (lifted A ha)).Nonempty :=
      ⟨_, ⟨⟨0, hk⟩, rfl⟩⟩
    have hc : ∀ x ∈ Set.range (lifted A ha), ∀ y ∈ Set.range (lifted A ha),
        x * y⁻¹ ∈ Set.range (lifted A ha) := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact hq i j
    let X := Subgroup.ofDiv _ hn hc
    exact ⟨X, (passes_iff A ha X).mpr ⟨hf, hi, rfl⟩⟩

theorem independent {m : ℕ} [NeZero m] (hb : ∀ i, (A i).q ∣ m) :
    Table A ha ↔ Table A hb :=
  (table_iff A ha).symm.trans (table_iff A hb)

/-- Even the value of the proposed product at one can be retained as
the unconstrained value of the continuation there. -/
theorem literal_iff_table :
    IsDedekindValue (fun s => ∏ i, (A i).value s) ↔ Table A ha := by
  rw [← table_iff A ha]
  constructor
  · exact fun h => ⟨⟨_, h⟩, fun _ _ => rfl⟩
  · rintro ⟨d, h⟩
    obtain ⟨K, fK, nfK, D, he⟩ := d.property
    let _ : Field K := fK
    let _ : NumberField K := nfK
    have hm : Matches A D.value := fun s hs => (h s hs).trans (congrFun he s).symm
    let E : DedekindContinuation K := {
      value := fun s => ∏ i, (A i).value s
      holomorphic := DifferentiableOn.fun_finsetProd fun i _ => (A i).regular
      euler_agreement := on_right A D hm }
    exact ⟨K, fK, nfK, E, rfl⟩

end Secondgen.Admission.OddURH.WX03.Descent

end
