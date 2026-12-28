import RoyalCourtContinuum.Projection.Spine.Universal

/-! Finite ranges at individual indices do not raise the cardinal threshold
when each target ultrafilter may have its own set of good indices. -/
set_option autoImplicit false
namespace RoyalCourtContinuum.Projection
open scoped Cardinal
universe u

def FinitePointwise (α β : Type u) : Prop :=
  ∃ (V : Ultrafilter β) (q : β → Ultrafilter α → α),
    (∀ i, (Set.range (q i)).Finite) ∧
    ∀ U, V.map (fun i => q i U) = U

open Filter in
/-- For each old index, sample through a second ultrafilter on finite
subsets of α. Each fixed output is eventually in the finite subset. -/
theorem pointwise_iff_universal {α β : Type u} [Infinite α] [Infinite β] (e : α ↪ β) :
    FinitePointwise α β ↔ UniversalProjection α β := by
  classical
  constructor
  · rintro ⟨V, q, _, hq⟩
    exact ⟨V, fun U => ⟨fun i => q i U, hq U⟩⟩
  · rintro ⟨V, hV⟩
    let f (U : Ultrafilter α) : β → α := Classical.choose (hV U)
    have hf (U : Ultrafilter α) : V.map (f U) = U := Classical.choose_spec (hV U)
    have hc : #(β × Finset α) ≤ #β := by
      rw [← Cardinal.mul_def, Cardinal.mk_finset_of_infinite α]
      have he : #α ≤ #β := Cardinal.mk_le_of_injective e.injective
      exact (mul_le_mul' (le_refl (#β)) he).trans_eq
        (Cardinal.mul_eq_self (Cardinal.aleph0_le_mk β))
    obtain ⟨encode⟩ := (Cardinal.le_def (β × Finset α) β).mp hc
    let decode : β → β × Finset α := Function.invFun encode
    have hd (p : β × Finset α) : decode (encode p) = p :=
      Function.leftInverse_invFun encode.injective p
    obtain ⟨z⟩ := Infinite.nonempty α
    let row (p : β × Finset α) (U : Ultrafilter α) :=
      if f U p.1 ∈ p.2 then f U p.1 else z
    let q (j : β) := row (decode j)
    let L := Ultrafilter.of (atTop : Filter (Finset α))
    let W := V.bind (fun i => L.map (fun s => encode (i, s)))
    refine ⟨W, q, ?_, ?_⟩
    · intro j
      apply (insert z (decode j).2 : Finset α).finite_toSet.subset
      rintro _ ⟨U, rfl⟩
      change (if f U (decode j).1 ∈ (decode j).2 then f U (decode j).1 else z) ∈
        insert z (decode j).2
      by_cases h : f U (decode j).1 ∈ (decode j).2
      · rw [if_pos h]
        exact Finset.mem_insert.mpr (Or.inr h)
      · rw [if_neg h]
        exact Finset.mem_insert.mpr (Or.inl rfl)
    · intro U
      apply Ultrafilter.eq_of_le
      apply Filter.le_def.mpr
      intro A hA
      have hv : {i : β | f U i ∈ A} ∈ V := by
        change A ∈ V.map (f U)
        rw [hf U]
        exact hA
      change {i : β | {s : Finset α | q (encode (i, s)) U ∈ A} ∈ L} ∈ V
      apply large_mono hv
      intro i hi
      have hlarge : {s : Finset α | q (encode (i, s)) U ∈ A} ∈
          (atTop : Filter (Finset α)) := by
        apply mem_of_superset (mem_atTop ({f U i} : Finset α))
        intro s hs
        have ht : f U i ∈ s := Finset.singleton_subset_iff.mp hs
        change row (decode (encode (i, s))) U ∈ A
        rw [hd]
        change (if f U i ∈ s then f U i else z) ∈ A
        rw [if_pos ht]
        exact hi
      exact Ultrafilter.of_le (atTop : Filter (Finset α)) hlarge

end RoyalCourtContinuum.Projection
