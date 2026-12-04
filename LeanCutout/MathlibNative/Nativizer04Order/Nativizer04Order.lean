import Nativizer04Order.CompleteLatticeCore

/-!
# Isolated order cutout receiver

Uses the copied 208-module Mathlib foundation, not an external Mathlib package.
The named declarations exercise the local indexed bounds and congruence required
by the N04.3 measurable-window proof. No measure theorem is assumed here.
-/
set_option autoImplicit false

namespace StokesNativizer04Order

open BTierLeanTreeMirror.NativeImports.Nativizer04.CompleteLatticeCore

universe u
variable {α : Type u} [CompleteLattice α]

theorem finite_budget_bound {f : Nat → α} {a : α}
    (h : ∀ k, f k ≤ a) : (⨆ k, f k) ≤ a :=
  BTierLeanTreeMirror.NativeImports.Nativizer04.CompleteLatticeCore.iSup_le h

theorem all_horizons_lower_bound {f : Nat → α} {a : α}
    (h : ∀ m, a ≤ f m) : a ≤ ⨅ m, f m :=
  BTierLeanTreeMirror.NativeImports.Nativizer04.CompleteLatticeCore.le_iInf h

theorem window_mass_expression_congr
    {f g : Nat → Nat → α} (h : ∀ m k, f m k = g m k) :
    (⨅ m, ⨆ k, f m k) = ⨅ m, ⨆ k, g m k :=
  BTierLeanTreeMirror.NativeImports.Nativizer04.CompleteLatticeCore.window_inf_sup_congr h

end StokesNativizer04Order
