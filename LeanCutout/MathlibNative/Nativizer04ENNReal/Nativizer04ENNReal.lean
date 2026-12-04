import Nativizer04ENNReal.ENNRealCore

/-!
# Isolated arithmetic receiver for the MMSM finite-window chain

The copied 657-module Mathlib foundation is local to this package. The
following endpoints exercise finite cancellation and the exact bounded
complement identity of the N04.3 window proof. No measure theorem is
assumed or certified by this source target.
-/

open ENNReal
open scoped ENNReal
set_option autoImplicit false

namespace StokesNativizer04ENNReal

open BTierLeanTreeMirror.NativeImports.Nativizer04

theorem finite_subtraction_involution {a b : ℝ≥0∞}
    (ha : a ≠ ∞) (hb : b ≤ a) : a - (a - b) = b :=
  ENNRealCore.sub_sub_cancel ha hb

theorem finite_left_cancel_subtraction {a b c : ℝ≥0∞}
    (ha : a ≠ ∞) (h : a + b ≤ c) : b ≤ c - a :=
  ENNRealCore.le_sub_of_add_le_left ha h

theorem window_complement_mass {f : Nat → ℝ≥0∞}
    (h : ∀ i, f i ≤ 1) : (1 - ⨆ i, f i) = ⨅ i, 1 - f i :=
  ENNRealCore.one_sub_iSup h

end StokesNativizer04ENNReal
