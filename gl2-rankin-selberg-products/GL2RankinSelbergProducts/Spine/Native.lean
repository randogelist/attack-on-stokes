import GL2RankinSelbergProducts.Spine.Seven

/-! No lift model, comparison theorem, exceptional classification, or quadratic
Euler family is used to identify the flag of an existing native record. -/

set_option autoImplicit false
noncomputable section
namespace GL2RankinSelbergProducts
open GL2Improvement GL2Improvement.Native GL2PairingData Filter
open scoped Classical

universe u
variable {K : Type u} [Field K] [NumberField K] (D : GL2Mismatch.Pair K) {s : Prop}

theorem native_iff_reduced :
    NativePD D s ↔ Reduced (places D) (x D) (y D) s :=
  pairing_iff_reduced (R := places D) (x := x D) (y := y D) (s := s)

/-- First-power equality detects the flag once the record exists. -/
theorem native_flag (h : NativePD D s) : s ↔ FirstAgree (x D) (y D) := by
  obtain ⟨P⟩ := h
  constructor
  · intro hs v
    exact congrFun (P.agree .w .z (Or.inr ⟨hs, Or.inl ⟨rfl, rfl⟩⟩)) (v, 0)
  · intro hfirst
    exact flag_of_first P.gram (powerBound D) hfirst (native_gap D hfirst)

/-- When the full fourth rows coincide, so do their first-power restrictions. -/
theorem native_all_flag (h : NativePD D s) :
    s ↔ row (x D) (y D) .w = row (x D) (y D) .z := by
  refine ⟨((native_iff_reduced D).mp h).same, ?_⟩
  intro e
  exact (native_flag D h).mpr (fun v => congrFun e (v, 0))

/-- The extra six analytic entries used when the two fourth rows differ. -/
def Six : Prop :=
  Entry (places D) (x D) (y D) .v .w 0 ∧ Extra (places D) (x D) (y D)

theorem native_distinct_iff :
    NativePD D False ↔ Seven (places D) (x D) (y D) ∧ Six D := by
  have h := distinct_branch (R := places D) (x := x D) (y := y D)
  refine h.trans ⟨fun p => ⟨p.1.seven, p.1.vw, p.2⟩, ?_⟩
  rintro ⟨b, vw, extra⟩
  exact ⟨⟨b.oo, b.ou, b.ov, b.ow, b.uv, b.uw, vw, b.ww⟩, extra⟩

/-- The arithmetic test for existence has no external flag. -/
def Criterion : Prop :=
  Seven (places D) (x D) (y D) ∧
  (row (x D) (y D) .w ≠ row (x D) (y D) .z → Six D)

theorem native_natural (h : Reduced (places D) (x D) (y D) s)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k : Bool) :
    Conclusion atTop s
      ((places D).proportion k a b (disagreement D))
      ((places D).proportion k a b (direction D.left D.right D.S))
      ((places D).proportion k a b (direction D.right D.left D.S)) :=
  GL2Improvement.Native.natural D h.full.assemble ha hab k

end GL2RankinSelbergProducts
end
