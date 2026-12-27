import FRONTIER10C.CFGeneration

/-!
Continued-fraction nodes record precisely the integer part and the finite
digit list. Membership in an intermediate field survives in both directions
through finite prefixes and taking fractional parts.
-/

namespace FRONTIER10C.DTA
noncomputable section
set_option autoImplicit false

abbrev CFNode := ℤ × List ℕ

def cfNode (a : CFCode) (n : ℕ) : CFNode :=
  (a.1, (List.range n).map a.2)

def cfNodeValue (w : CFNode) (x : ℝ) : ℝ :=
  (w.1 : ℝ) + w.2.foldr cfStep (Int.fract x)

/-- A node depends only on the digits used to reach its depth. -/
theorem cfNodeValue_eq (a : CFCode) (n : ℕ) (x : ℝ) :
    cfNodeValue (cfNode a n) x = cfStage a (Int.fract x) n := by
  change (a.1 : ℝ) + ((List.range n).map a.2).foldr cfStep (Int.fract x) = _
  rw [List.foldr_map, cfStage_eq] <;> rfl

private theorem cfNode_add_mem (E : IntermediateField ℚ ℝ)
    {c : ℝ} (hc : c ∈ E) (x : ℝ) : c + x ∈ E ↔ x ∈ E := by
  constructor
  · intro h
    simpa only [add_sub_cancel_left] using E.sub_mem h hc
  · exact E.add_mem hc

/-- No exclusion of poles is needed for this field-membership identity. -/
private theorem cfNode_step_mem (k : ℕ) (x : ℝ) (E : IntermediateField ℚ ℝ) :
    cfStep k x ∈ E ↔ x ∈ E := by
  have hc : (k : ℝ) + 1 ∈ E := E.add_mem (E.natCast_mem k) E.one_mem
  unfold cfStep
  constructor
  · intro h
    apply (cfNode_add_mem E hc x).mp
    simpa only [inv_inv] using E.inv_mem h
  · exact fun h => E.inv_mem ((cfNode_add_mem E hc x).mpr h)

private theorem cfNode_foldr_mem (l : List ℕ) (x : ℝ) (E : IntermediateField ℚ ℝ) :
    l.foldr cfStep x ∈ E ↔ x ∈ E := by
  induction l with
  | nil => exact Iff.rfl
  | cons k l ih => exact (cfNode_step_mem k (l.foldr cfStep x) E).trans ih

/-- Each finite continued-fraction stage preserves membership in any given
intermediate field, for all real tails including zero. -/
theorem cfStage_mem (a : CFCode) (n : ℕ) (x : ℝ) (E : IntermediateField ℚ ℝ) :
    cfStage a x n ∈ E ↔ x ∈ E := by
  have h := (cfNode_add_mem E (E.intCast_mem a.1)
    (((List.range n).map a.2).foldr cfStep x)).trans
      (cfNode_foldr_mem ((List.range n).map a.2) x E)
  rw [List.foldr_map] at h
  exact h

theorem cfNodeValue_mem (w : CFNode) (x : ℝ) (E : IntermediateField ℚ ℝ) :
    cfNodeValue w x ∈ E ↔ x ∈ E := by
  refine (cfNode_add_mem E (E.intCast_mem w.1) _).trans
    ((cfNode_foldr_mem w.2 (Int.fract x) E).trans ?_)
  constructor
  · intro h
    simpa only [Int.fract_add_floor] using E.add_mem h (E.intCast_mem ⌊x⌋)
  · exact fun h => E.sub_mem h (E.intCast_mem ⌊x⌋)

theorem cfNode_injective (a : CFCode) : Function.Injective (cfNode a) := by
  intro n m h
  simpa only [cfNode, List.length_map, List.length_range] using
    congrArg (fun w : CFNode => w.2.length) h

/-- Extend the finite digit list by zero after its last digit. -/
theorem cfNode_surjective :
    Function.Surjective (fun z : CFCode × ℕ => cfNode z.1 z.2) := by
  rintro ⟨b, l⟩
  let f : ℕ → ℕ := fun i => if h : i < l.length then l[i] else 0
  refine ⟨((b, f), l.length), ?_⟩
  change (b, (List.range l.length).map f) = (b, l)
  refine Prod.ext rfl ?_
  change (List.range l.length).map f = l
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simp [f, hi]

end
end FRONTIER10C.DTA
