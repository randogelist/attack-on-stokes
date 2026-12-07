import Init

/-!
# Native finite folds on Fin

Ordered finite sums are primitive recursive on the number of coordinates.
The operation and its identity are explicit parameters. No Mathlib typeclass,
Finset, Fintype, quotient or arithmetic tactic is needed by this core.
The compatibility layer supplies the canonical additive-monoid laws.
Prepared source; no native compilation receipt.
-/
set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.SmallIdentities.FiniteFoldCore

universe u v
variable {A : Type u} {B : Type v}

/-- Ordered right fold over all coordinates of Fin n. -/
def foldFin (zero : A) (add : A → A → A) :
    (n : Nat) → (Fin n → A) → A
  | 0, _ => zero
  | n + 1, f => add (f 0) (foldFin zero add n (fun i => f i.succ))

theorem foldFin_zero (zero : A) (add : A → A → A) (f : Fin 0 → A) :
    foldFin zero add 0 f = zero := rfl

theorem foldFin_succ (zero : A) (add : A → A → A)
    (n : Nat) (f : Fin (n + 1) → A) :
    foldFin zero add (n + 1) f =
      add (f 0) (foldFin zero add n (fun i => f i.succ)) := rfl

theorem foldFin_congr (zero : A) (add : A → A → A)
    (n : Nat) (f g : Fin n → A) (h : ∀ i, f i = g i) :
    foldFin zero add n f = foldFin zero add n g :=
  congrArg (foldFin zero add n) (funext h)

/-- A zero-preserving, operation-preserving map commutes with the fold. -/
theorem foldFin_map (za : A) (aa : A → A → A)
    (zb : B) (ab : B → B → B) (F : A → B)
    (hz : F za = zb) (ha : ∀ x y, F (aa x y) = ab (F x) (F y))
    (n : Nat) (f : Fin n → A) :
    F (foldFin za aa n f) = foldFin zb ab n (fun i => F (f i)) := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    change F (aa (f 0) (foldFin za aa n (fun i => f i.succ))) =
      ab (F (f 0)) (foldFin zb ab n (fun i => F (f i.succ)))
    rw [ha, ih]

/-- Pointwise pairing of two coordinate lists is compatible with the
fold when the binary operation satisfies the indicated interchange law. -/
theorem foldFin_zip (zero : A) (add : A → A → A)
    (hz : add zero zero = zero)
    (interchange : ∀ a b c d,
      add (add a b) (add c d) = add (add a c) (add b d))
    (n : Nat) (f g : Fin n → A) :
    foldFin zero add n (fun i => add (f i) (g i)) =
      add (foldFin zero add n f) (foldFin zero add n g) := by
  induction n with
  | zero => exact hz.symm
  | succ n ih =>
    change add (add (f 0) (g 0))
        (foldFin zero add n (fun i => add (f i.succ) (g i.succ))) =
      add (add (f 0) (foldFin zero add n (fun i => f i.succ)))
        (add (g 0) (foldFin zero add n (fun i => g i.succ)))
    rw [ih]
    exact interchange _ _ _ _

/-- A fold of zero coordinates is zero, using only the zero law. -/
theorem foldFin_const_zero (zero : A) (add : A → A → A)
    (hz : add zero zero = zero) (n : Nat) :
    foldFin zero add n (fun _ => zero) = zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change add zero (foldFin zero add n (fun _ => zero)) = zero
    rw [ih, hz]

end BTierLeanTreeMirror.NativeImports.SmallIdentities.FiniteFoldCore
