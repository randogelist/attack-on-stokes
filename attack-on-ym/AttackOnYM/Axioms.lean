import AttackOnYM.NSEObstruction

/-!
# Explicitly authorized conditional research input AX01

This is a custom research axiom, NOT a proved Navier–Stokes counterexample.
It is confined to the attack-on-ym package. No YM conclusion, persistence
estimate, Fourierman divergence, or continuum existence is axiomatized here.
The axiom-free receiving interfaces remain separately importable.
-/

set_option autoImplicit false

namespace AttackOnYM

/-- User-selected obstruction of the literal periodic NSE_B proposition.
Equivalently, one positive viscosity has one nonregular smooth datum.
This does not assert failure at every viscosity. -/
axiom AX_NSE_B_T3_OBSTRUCTION : ¬ NSE_B_T3

theorem obstructed_datum_from_axiom : Nonempty ObstructedDatum :=
  obstructed_datum_of_not_NSE_B_T3 AX_NSE_B_T3_OBSTRUCTION

end AttackOnYM
