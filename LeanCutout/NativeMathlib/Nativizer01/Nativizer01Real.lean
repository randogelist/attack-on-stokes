import Mathlib.Data.Real.Basic

/-!
# Nativizer 01 real-number receiver

This isolated target exercises the copied Real.Basic module as the local
Mathlib provider. It does not import the live MMSM package.
-/

namespace StokesNativizer01Real

abbrev PositiveViscosity := {ν : ℝ // 0 < ν}

theorem positiveViscosity_ne_zero (ν : PositiveViscosity) : (ν : ℝ) ≠ 0 :=
  ne_of_gt ν.property

end StokesNativizer01Real
