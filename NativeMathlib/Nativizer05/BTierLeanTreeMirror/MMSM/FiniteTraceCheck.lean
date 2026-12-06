import BTierLeanTreeMirror.MMSM.FiniteTrace

open Set BTierLeanTreeMirror.MMSM
set_option autoImplicit false

universe u v

variable {D : Type u} (W : Windows.{u,v} D) (c : Cost W) (m k : Nat) (A : Set D)

example : (⋃ n, finiteTraces W c m n) = W.admitted m := finiteTraces_exhaust W c m

example (a : D) : a ∈ W.admitted m ↔ ∃ w, W.trace m w = a := Iff.rfl

example (a : D) : a ∈ W.allAdmitted ↔ ∀ n, a ∈ W.admitted n :=
  W.mem_allAdmitted_iff a

example : finiteTraces W c m k ⊆ W.admitted m := fun _ ⟨w, hw, _⟩ => ⟨w, hw⟩

example : (⋃ n, finiteTraces W c m n) ∩ A = W.admitted m ∩ A := by
  rw [finiteTraces_exhaust]
