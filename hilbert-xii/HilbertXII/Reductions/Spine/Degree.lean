import HilbertXII.Reductions.Spine.Tables

/-! BX124. The uniform degree obstruction works for an arbitrary set
of entries. The extension of large prime degree comes from BX10. -/

noncomputable section
namespace HilbertXII.Reductions.Tables
open Module

variable {B L : Type*} [Field B] [Field L] [Algebra B L]

private theorem divides_of_le {U V : IntermediateField B L} (h : U ≤ V) :
    finrank B U ∣ finrank B V := by
  let f := IntermediateField.inclusion h
  letI : Algebra U V := f.toRingHom.toAlgebra
  letI : IsScalarTower B U V :=
    IsScalarTower.of_algebraMap_eq fun b => (f.commutes b).symm
  exact ⟨finrank U V, (finrank_mul_finrank B U V).symm⟩

private theorem omit_prime {p : ℕ} (hp : p.Prime)
    {U V : IntermediateField B L} [FiniteDimensional B U] [FiniteDimensional B V]
    (hu : ¬ p ∣ finrank B U) (hv : finrank B V < p) :
    ¬ p ∣ finrank B ↥(U ⊔ V) := by
  obtain ⟨r, hr⟩ := divides_of_le (show U ≤ U ⊔ V from le_sup_left)
  have hlo : 0 < finrank B ↥(U ⊔ V) := finrank_pos
  have hhi := IntermediateField.finrank_sup_le U V
  rw [hr] at hlo hhi ⊢
  have hr0 : 0 < r := by
    by_contra! h
    rw [show r = 0 by omega, mul_zero] at hlo
    exact (lt_irrefl _ hlo)
  have hrV : r ≤ finrank B V := le_of_mul_le_mul_left hhi (finrank_pos : 0 < finrank B U)
  intro h
  exact (not_le_of_gt (hrV.trans_lt hv)) (Nat.le_of_dvd hr0 ((hp.dvd_mul.mp h).resolve_left hu))

/-- Every finite sublist gives a degree with prime factors below p. -/
theorem finite_degree {p : ℕ} (hp : p.Prime) (S : Finset L)
    (hS : ∀ x ∈ S, FiniteDimensional B (IntermediateField.adjoin B ({x} : Set L)) ∧
      finrank B (IntermediateField.adjoin B ({x} : Set L)) < p) :
    FiniteDimensional B (IntermediateField.adjoin B (S : Set L)) ∧
      ¬ p ∣ finrank B (IntermediateField.adjoin B (S : Set L)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      rw [Finset.coe_empty, IntermediateField.adjoin_empty]
      exact ⟨inferInstance, by rw [IntermediateField.finrank_bot]; exact hp.not_dvd_one⟩
  | @insert x s _ ih =>
      obtain ⟨hx, hx'⟩ := hS x (Finset.mem_insert_self _ _)
      obtain ⟨hs, hs'⟩ := ih (fun y hy => hS y (Finset.mem_insert_of_mem hy))
      letI := hx
      letI := hs
      rw [Finset.coe_insert, ← Set.singleton_union, Set.union_comm, IntermediateField.adjoin_union]
      exact ⟨inferInstance, omit_prime hp hs' hx'⟩

/-- An arbitrary union of small entries still misses the specified
element, because a field expression uses finitely many of them. -/
theorem missing_element {p : ℕ} (hp : p.Prime) {S : Set L}
    (hS : ∀ x ∈ S, FiniteDimensional B (IntermediateField.adjoin B ({x} : Set L)) ∧
      finrank B (IntermediateField.adjoin B ({x} : Set L)) < p)
    (y : L) (hy : finrank B (IntermediateField.adjoin B ({y} : Set L)) = p) :
    y ∉ IntermediateField.adjoin B S := by
  intro h
  obtain ⟨s, hs, hys⟩ := IntermediateField.exists_finset_of_mem_adjoin h
  have hn := (finite_degree hp s (B := B) (fun x hx => hS x (hs hx))).2
  have hle : IntermediateField.adjoin B ({y} : Set L) ≤
      IntermediateField.adjoin B (s : Set L) := IntermediateField.adjoin_simple_le_iff.mpr hys
  have hd := divides_of_le hle
  rw [hy] at hd
  exact hn hd

/-- The twist values may themselves have higher degrees than the entries.
It suffices that all entries lie in S and all multipliers lie in B(S). -/
theorem obstruction {p : ℕ} (hp : p.Prime) {B : Type*} [Field B] [Algebra B ℂ]
    {S V : Set ℂ}
    (hS : ∀ x ∈ S, FiniteDimensional B (IntermediateField.adjoin B ({x} : Set ℂ)) ∧
      finrank B (IntermediateField.adjoin B ({x} : Set ℂ)) < p)
    (hV : V ⊆ IntermediateField.adjoin B S)
    (target : IntermediateField B ℂ) (y : ℂ) (hyt : y ∈ target)
    (hy : finrank B (IntermediateField.adjoin B ({y} : Set ℂ)) = p) :
    ¬ target ≤ IntermediateField.adjoin B V := by
  intro h
  exact missing_element hp hS y hy (IntermediateField.adjoin_le_iff.mpr hV (h hyt))

end HilbertXII.Reductions.Tables
end
