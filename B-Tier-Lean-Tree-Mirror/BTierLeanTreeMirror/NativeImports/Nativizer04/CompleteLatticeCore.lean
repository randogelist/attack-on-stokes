/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the accompanying file LICENSE.
Authors: Johannes Hölzl

Modified for attack-on-stokes, Nativizer 04, batch N04.4.
Pinned Mathlib revision: db584cd6d46c92f209a44c0f1c829460d327499d.
Source: Mathlib/Order/CompleteLattice/Defs.lean and Basic.lean.
Copy the indexed supremum proofs and their order-dual counterparts into
a project namespace. Expand the set-bound lemmas directly to the shared
complete-semilattice fields; do not invoke the original indexed theorems.
Canonical order classes and indexed sup/inf definitions remain shared.
N03 needs only CompleteLattice.Defs, not the higher-level Basic module.
This is source preparation, not a native compiler receipt.
-/
import Mathlib.Order.CompleteLattice.Defs

set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.Nativizer04.CompleteLatticeCore

universe u v
variable {α : Type u} {ι : Sort v}

section Sup
variable [CompleteSemilatticeSup α] {s : Set α} {a : α}

/-- Pinned le_sSup, with the typeclass field exposed directly. -/
theorem le_sSup (h : a ∈ s) : a ≤ sSup s :=
  (CompleteSemilatticeSup.isLUB_sSup s).1 h

/-- Pinned sSup_le, with the typeclass field exposed directly. -/
theorem sSup_le (h : ∀ b ∈ s, b ≤ a) : sSup s ≤ a :=
  (CompleteSemilatticeSup.isLUB_sSup s).2 h

end Sup

section Inf
variable [CompleteSemilatticeInf α] {s : Set α} {a : α}

/-- Explicit order-dual of the pinned le_sSup proof. -/
theorem sInf_le (h : a ∈ s) : sInf s ≤ a :=
  (CompleteSemilatticeInf.isGLB_sInf s).1 h

/-- Explicit order-dual of the pinned sSup_le proof. -/
theorem le_sInf (h : ∀ b ∈ s, a ≤ b) : a ≤ sInf s :=
  (CompleteSemilatticeInf.isGLB_sInf s).2 h

end Inf

section Congruence

/-- Pinned indexed supremum congruence, with the function argument explicit. -/
theorem iSup_congr [SupSet α] {f g : ι → α}
    (h : ∀ i, f i = g i) : (⨆ i, f i) = ⨆ i, g i :=
  congrArg (fun t : ι → α => iSup t) (funext h)

/-- Explicit dual of indexed supremum congruence. -/
theorem iInf_congr [InfSet α] {f g : ι → α}
    (h : ∀ i, f i = g i) : (⨅ i, f i) = ⨅ i, g i :=
  congrArg (fun t : ι → α => iInf t) (funext h)

end Congruence

section Bounds
variable [CompleteLattice α] {f g : ι → α} {a : α}

/-- Pinned le_iSup, redirected to the local set bound. -/
theorem le_iSup (f : ι → α) (i : ι) : f i ≤ iSup f :=
  CompleteLatticeCore.le_sSup ⟨i, rfl⟩

/-- Pinned iSup_le, redirected to the local set bound. -/
theorem iSup_le (h : ∀ i, f i ≤ a) : iSup f ≤ a :=
  CompleteLatticeCore.sSup_le fun _ ⟨i, eq⟩ => eq ▸ h i

/-- Explicit order-dual of le_iSup. -/
theorem iInf_le (f : ι → α) (i : ι) : iInf f ≤ f i :=
  CompleteLatticeCore.sInf_le ⟨i, rfl⟩

/-- Explicit order-dual of iSup_le. -/
theorem le_iInf (h : ∀ i, a ≤ f i) : a ≤ iInf f :=
  CompleteLatticeCore.le_sInf fun _ ⟨i, eq⟩ => eq ▸ h i

/-- Pinned le_iSup_of_le, through the local indexed bound. -/
theorem le_iSup_of_le (i : ι) (h : a ≤ f i) : a ≤ iSup f :=
  h.trans (CompleteLatticeCore.le_iSup f i)

/-- Explicit order-dual of le_iSup_of_le. -/
theorem iInf_le_of_le (i : ι) (h : f i ≤ a) : iInf f ≤ a :=
  (CompleteLatticeCore.iInf_le f i).trans h

end Bounds

/-- Congruence of the two-index infimum/supremum expression in window_mass. -/
theorem window_inf_sup_congr [SupSet α] [InfSet α]
    {f g : Nat → Nat → α} (h : ∀ m k, f m k = g m k) :
    (⨅ m, ⨆ k, f m k) = ⨅ m, ⨆ k, g m k :=
  CompleteLatticeCore.iInf_congr fun m => CompleteLatticeCore.iSup_congr (h m)

end BTierLeanTreeMirror.NativeImports.Nativizer04.CompleteLatticeCore
