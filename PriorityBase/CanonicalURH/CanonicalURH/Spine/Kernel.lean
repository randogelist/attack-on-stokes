import CanonicalURH.Spine.Admission
import Mathlib

/-! BX09. Exact row admission for the project's quadratic kernel.
The arithmetic infinitude theorem remains an explicit hypothesis. -/
set_option autoImplicit false
namespace CanonicalURH
open BKQRHDualHB CX01OZDI BKQ BKQ.RHRamanujan

theorem kernel_row_shape (q : kernelFamily.Object) :
    ∃ d : ℂ, kernelFamily.zero q (1/2 + d) ∧
      {z | kernelFamily.zero q z} ⊆ ({1/2 + d, 1/2 - d} : Set ℂ) := by
  let d : ℂ := displacement (localEnergy q.val.1 q.val.2)
  refine ⟨d, ?_, ?_⟩
  · change (1/2 + d - 1/2)^2 - d^2 = 0
    ring
  · intro z hz
    change (z - 1/2)^2 - d^2 = 0 at hz
    have hp : (z - (1/2 + d)) * (z - (1/2 - d)) = 0 := by
      calc
        _ = (z - 1/2)^2 - d^2 := by ring
        _ = 0 := hz
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, mul_eq_zero,
      sub_eq_zero] using hp

theorem kernel_admission {J : Type*} (G : J → ℂ → Prop)
    (h : ∀ j, (∃ z, G j z) → Set.Infinite {z | G j z}) :
    admission G kernelFamily ↔ OZDI.Statement := by
  constructor
  · rintro ⟨a,ha⟩
    apply kernel_urh_iff_ozdi.mp
    intro q _ _
    obtain ⟨d,hd,hs⟩ := kernel_row_shape q
    have hi := h (a q) ⟨_,(ha q _).mp hd⟩
    have hf : Set.Finite ({1/2 + d, 1/2 - d} : Set ℂ) :=
      (Set.finite_singleton (1/2 - d)).insert _
    exact (hi (hf.subset fun z hz => hs ((ha q z).mpr hz))).elim
  · intro ho
    have he : ∀ q : kernelFamily.Object, False := fun q =>
      q.property.1.1 (relation_zero_of_ozdi ho q.val.1 q.property.1.2.1)
    exact ⟨fun q => (he q).elim, fun q _ => (he q).elim⟩

#print axioms kernel_row_shape
#print axioms kernel_admission
end CanonicalURH
