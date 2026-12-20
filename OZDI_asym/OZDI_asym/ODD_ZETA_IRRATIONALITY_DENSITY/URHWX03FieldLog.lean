import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Transport
import Mathlib.FieldTheory.PrimitiveElement

/-!
# WX-03. The logarithmic coefficient sequence of a field

Identify equal rows by the ideal series. Detect complete splitting by
the first trace, including for fields which need not be normal.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.Descent

open NumberField WX01.PlaceLog
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

def fieldRow := coeff (fun _ : WX02.Place K => (1 : ℂ))

theorem row_log : EulerLog (fieldRow K) (dedekindZeta K) := field_log K

theorem row_support {m : ℕ} (hm : ¬ IsPrimePow m) : fieldRow K m = 0 :=
  coeff_vanish _ hm

theorem row_prime (p : Nat.Primes) : fieldRow K p.val = (primeCount K p : ℂ) := by
  rw [fieldRow, coeff_prime _ p.property]
  simp [traceOne, primeCount]

theorem row_split (p : Nat.Primes) :
    fieldRow K p.val = (Module.finrank ℚ K : ℂ) ↔ Split K p := by
  rw [row_prime, Nat.cast_inj, split_iff]

variable {K} {L : Type} [Field L] [NumberField L]

theorem row_congr (e : K ≃ₐ[ℚ] L) : fieldRow K = fieldRow L := by
  funext m
  by_cases hm : m = 0
  · subst m
    rw [row_support K not_isPrimePow_zero, row_support L not_isPrimePow_zero]
  · exact (row_log K).coeff_eq (row_log L) (fun s _ => congrFun (zeta_congr e) s) hm

theorem split_congr (e : K ≃ₐ[ℚ] L) (p : Nat.Primes) : Split K p ↔ Split L p := by
  rw [← row_split, ← row_split, row_congr e, e.toLinearEquiv.finrank_eq]

theorem split_of_embedding [IsGalois ℚ L] (e : K →ₐ[ℚ] L) (p : Nat.Primes)
    (hp : Split L p) : Split K p :=
  (split_congr e.equivFieldRange p).mpr (split_below L e.fieldRange p hp)

theorem subfields_finite (B : Type) [Field B] [NumberField B] :
    Finite (IntermediateField ℚ B) :=
  Field.finite_intermediateField_of_exists_primitive_element ℚ B
    (Field.exists_primitive_element ℚ B)

def badDiscr (B : Type) [Field B] [NumberField B] : Finset Nat.Primes :=
  (Finset.range ((discr B).natAbs + 1)).subtype Nat.Prime

theorem outside_discr (B : Type) [Field B] [NumberField B] (p : Nat.Primes)
    (hp : p ∉ badDiscr B) : ¬ p.val ∣ (discr B).natAbs := by
  intro hd
  have hn := Int.natAbs_pos.mpr (discr_ne_zero B)
  exact hp (Finset.mem_subtype.mpr (Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_of_dvd hn hd))))

theorem split_outside (B : Type) [Field B] [NumberField B] [IsGalois ℚ B]
    (S : Finset Nat.Primes) : ∃ p ∉ S, Split B p := by
  obtain ⟨p, hp, hf⟩ := degree_one_outside B (S ∪ badDiscr B)
  exact ⟨p, fun h => hp (Finset.mem_union_left _ h),
    split_of_degree_one B p (outside_discr B p fun h => hp (Finset.mem_union_right _ h)) hf⟩

end Secondgen.Admission.OddURH.WX03.Descent

end
