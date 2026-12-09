import Mathlib.NumberTheory.LSeries.RiemannZeta

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

/-- Literal Mathlib Riemann hypothesis, not a free predicate or proxy. -/
abbrev CLASSICAL_RH : Prop := _root_.RiemannHypothesis

end TheEndOfRH
