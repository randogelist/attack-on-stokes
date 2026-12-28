import CanonicalURH.M149Transfer.Spine.Receiver
import CanonicalURH.Spine.Public

/-! Comparison with the project's descriptor-indexed registry. -/
set_option autoImplicit false
noncomputable section
namespace UniversalRHTransfer
variable {D : Type*}

def ofRegistry (R : URH.Registry D) : Germs D :=
  ⟨R.germ, R.dual, R.phase⟩

theorem native_iff (R : URH.Registry D) :
    (ofRegistry R).Canonical ↔ URH.Canonical R := by
  constructor
  · intro h
    refine ⟨h.1, (URH.admission_iff R).mpr ?_⟩
    intro j z hj
    exact h.2 j.val.1 j.val.2 z j.property ((R.mark_iff j z).mp hj)
  · intro h
    refine ⟨h.1, ?_⟩
    intro d f z hf hz
    let j : R.Completed := ⟨(d, f), hf⟩
    exact (URH.admission_iff R).mp h.2 j z ((R.mark_iff j z).mpr hz)

end UniversalRHTransfer
end
