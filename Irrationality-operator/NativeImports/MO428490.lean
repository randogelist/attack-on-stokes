import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# MO-428490 native operator precompile surface

This is an import-only donor module. It does not import the MO-428490
candidate proofs, state the target theorem, or submit a closure attempt.
Its purpose is to make the exact Mathlib/project-native operator surface
a named, isolated Lean target so the assigned E worker can precompile and
retain compatible compiled artifacts on the native E cache.
-/

/-! ## Polynomial trace and Chebyshev composition -/
#check Polynomial.Chebyshev.C_add_two
#check Polynomial.Chebyshev.S_add_two
#check Polynomial.Chebyshev.S_eq
#check Polynomial.Chebyshev.C_eq_S_sub_X_mul_S
#check Polynomial.Chebyshev.C_mul_C
#check Polynomial.Chebyshev.C_mul

/-! ## Lucas–Lehmer and Lucas primality donors -/
#check LucasLehmer.lucas_lehmer_sufficiency
#check LucasLehmer.lucas_lehmer_necessity
#check LucasLehmer.order_ω
#check LucasLehmer.order_ineq
#check lucas_primality
#check reverse_lucas_primality
#check lucas_primality_iff

/-! ## Finite-field Frobenius and multiplicative order -/
#check FiniteField.frobeniusAlgHom
#check FiniteField.coe_frobeniusAlgHom
#check FiniteField.frobeniusAlgEquivOfAlgebraic
#check FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic
#check orderOf_dvd_iff_pow_eq_one

/-! ## Quadratic-character and simple-extension degree interfaces -/
#check legendreSym.eq_one_iff
#check legendreSym.eq_neg_one_iff
#check legendreSym.eq_zero_iff
#check IntermediateField.adjoin.finrank
#check IntermediateField.finrank_adjoin_simple_eq_one_iff
#check minpoly.degree_dvd
