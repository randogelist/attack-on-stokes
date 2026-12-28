import GL2RankinSelbergProducts.Spine.Native
import GL2RankinSelbergProducts.Spine.Newton

/-! Exact characterization of native PairingData using only the grouped
coefficient factors of the same pair. This reduction does not supply
global automorphic transfers. -/

set_option autoImplicit false
noncomputable section
namespace GL2RankinSelbergProducts
open GL2Improvement GL2Improvement.Native GL2PairingData Filter
open scoped Classical

universe u
variable {K : Type u} [Field K] [NumberField K] (D : GL2Mismatch.Pair K) {s : Prop}

theorem native_exists_iff : (∃ t : Prop, NativePD D t) ↔ Criterion D := by
  constructor
  · rintro ⟨t, h⟩
    have H := (native_iff_reduced D).mp h
    exact ⟨H.base.seven, fun ne => ⟨H.base.vw, H.extra (fun ht => ne (H.same ht))⟩⟩
  · rintro ⟨base, extra⟩
    by_cases he : row (x D) (y D) .w = row (x D) (y D) .z
    · exact ⟨True, (native_equal_iff D).mpr ⟨base, he⟩⟩
    · exact ⟨False, (native_distinct_iff D).mpr ⟨base, extra he⟩⟩

theorem all_iff_first (h : Criterion D) :
    row (x D) (y D) .w = row (x D) (y D) .z ↔ FirstAgree (x D) (y D) := by
  obtain ⟨t, hpd⟩ := (native_exists_iff D).mpr h
  exact (native_all_flag D hpd).symm.trans (native_flag D hpd)

/-- No Comparison or EulerInputs parameters. The criterion is an analytic
condition on the seven common series and, if needed, six additional ones. -/
theorem GL2_NATIVE_PAIRING_REDUCED :
    NativePD D s ↔ Criterion D ∧ (s ↔ FirstAgree (x D) (y D)) := by
  constructor
  · intro h
    exact ⟨(native_exists_iff D).mp ⟨s,h⟩, native_flag D h⟩
  · rintro ⟨c, hs⟩
    obtain ⟨t, h⟩ := (native_exists_iff D).mpr c
    have e : s = t := propext (hs.trans (native_flag D h).symm)
    rw [e]
    exact h

theorem GL2_NATIVE_NATURAL_REDUCED (h : Criterion D)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k : Bool) :
    Conclusion atTop (FirstAgree (x D) (y D))
      ((places D).proportion k a b (disagreement D))
      ((places D).proportion k a b (direction D.left D.right D.S))
      ((places D).proportion k a b (direction D.right D.left D.S)) :=
  native_natural D ((native_iff_reduced D).mp
    ((GL2_NATIVE_PAIRING_REDUCED D).mpr ⟨h, Iff.rfl⟩)) ha hab k

end GL2RankinSelbergProducts
end
