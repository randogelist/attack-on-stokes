import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.NumberTheory.PellMatiyasevic
import Mathlib.RingTheory.ZMod.Torsion
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Prime.Pow
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.RingTheory.Coprime.Basic

/-!
# MO-428490 native operator precompile surface

This is an import-only donor module. It does not import the MO-428490
candidate proofs, state the target theorem, or submit a closure attempt.
Its purpose is to make the exact Mathlib/project-native operator surface
a named, isolated Lean target so the assigned E worker can precompile and
retain compatible compiled artifacts on the native E cache.
-/

/-! ## Polynomial trace and Chebyshev composition -/
#check Polynomial.Chebyshev.C_zero
#check Polynomial.Chebyshev.C_one
#check Polynomial.Chebyshev.C_add_two
#check Polynomial.Chebyshev.C_sub_two
#check Polynomial.Chebyshev.S_zero
#check Polynomial.Chebyshev.S_one
#check Polynomial.Chebyshev.S_neg_one
#check Polynomial.Chebyshev.S_add_two
#check Polynomial.Chebyshev.S_add_one
#check Polynomial.Chebyshev.S_sub_two
#check Polynomial.Chebyshev.S_eq
#check Polynomial.Chebyshev.C_eq_S_sub_X_mul_S
#check Polynomial.Chebyshev.C_mul_C
#check Polynomial.Chebyshev.C_mul

/-! ## Lucas–Lehmer and Lucas primality donors -/
#check LucasLehmer.X
#check LucasLehmer.X.mul_fst
#check LucasLehmer.X.mul_snd
#check LucasLehmer.X.card_eq
#check LucasLehmer.X.ω
#check LucasLehmer.X.ωb
#check LucasLehmer.X.ω_mul_ωb
#check LucasLehmer.X.ωb_mul_ω
#check LucasLehmer.X.ωUnit
#check LucasLehmer.X.ωUnit_coe
#check LucasLehmer.X.ω_pow_eq_neg_one
#check LucasLehmer.X.ω_pow_eq_one
#check lucas_lehmer_sufficiency
#check lucas_lehmer_necessity
#check LucasLehmer.order_ω
#check LucasLehmer.order_ineq
#check lucas_primality
#check reverse_lucas_primality
#check lucas_primality_iff

/-! ## Finite-field Frobenius and multiplicative order -/
#check FiniteField.frobeniusAlgHom
#check FiniteField.coe_frobeniusAlgHom
#check FiniteField.frobeniusAlgEquivOfAlgebraic
#check FiniteField.orderOf_frobeniusAlgHom
#check FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic
#check FiniteField.roots_X_pow_card_sub_X
#check ZMod.frobenius_zmod
#check ZMod.orderOf_units_dvd_card_sub_one
#check ZMod.orderOf_dvd_card_sub_one

#check FiniteField.Extension.frob
#check FiniteField.Extension.frob_apply
#check FiniteField.Extension.frob_iterate_apply
#check FiniteField.Extension.exists_frob_pow_eq
#check FiniteField.finrank_extension
#check FiniteField.card_algEquiv_extension
#check orderOf_dvd_iff_pow_eq_one


/-! ## Fibonacci strong divisibility (the c=3 Lucas specialization) -/
#check Nat.fib_zero
#check Nat.fib_one
#check Nat.fib_add_two
#check Nat.fib_two_mul
#check Nat.fib_two_mul_add_one
#check Nat.fib_two_mul_add_two
#check Nat.fib_gcd
#check Nat.isStrongDvdSequence_fib
#check Nat.isDvdSequence_fib
#check Nat.fib_coprime_fib_succ



/-! ## GCD transport through sums and products -/
#check Nat.dvd_antisymm
#check Nat.dvd_add_iff_left
#check Nat.Coprime.dvd_mul_right
#check Nat.dvd_mul_of_dvd_left
#check Nat.dvd_mul_of_dvd_right
#check Nat.gcd_greatest

/-! ## Euclidean gcd induction and coprime cancellation -/
#check Nat.gcd.induction
#check Nat.gcd_rec
#check Nat.gcd_mul_left
#check Nat.gcd_dvd_left
#check Nat.gcd_dvd_right
#check Nat.dvd_gcd
#check Nat.Coprime.coprime_dvd_left
#check Nat.Coprime.coprime_dvd_right
#check Nat.Coprime.dvd_of_dvd_mul_left
#check Nat.Coprime.dvd_of_dvd_mul_right
#check Nat.gcd_sub_self_left
#check Nat.gcd_self_sub_left

/-! ## Pell recurrence (the c=4 Lucas-U specialization) -/
#check Pell.pell
#check Pell.xn
#check Pell.yn
#check Pell.yn_zero
#check Pell.yn_one
#check Pell.yn_succ
#check Pell.xn_add
#check Pell.yn_add
#check Pell.yz_sub
#check Pell.yn_succ_succ
#check Pell.yz_succ_succ
#check Pell.y_mul_dvd
#check Pell.xy_coprime
#check Pell.y_dvd_iff
#check Pell.y_mul_dvd
#check Pell.dvd_of_ysq_dvd
#check Pell.yn_modEq_two


/-! ## Prime-power one-step allocation theorem -/
#check Nat.succ_dvd_or_succ_dvd_of_succ_sum_dvd_mul
#check Nat.Prime.pow_dvd_iff_le_factorization
#check Nat.factorization_mul
#check Nat.factorization_mul_apply_of_coprime
#check Nat.factorization_prime_le_iff_dvd

/-! ## Prime-power allocation proof support -/
#check Nat.dvd_sub
#check Nat.dvd_pow_self
#check Nat.eq_one_of_dvd_coprimes
#check Nat.Prime.ne_one
#check Nat.mul_dvd_of_dvd_div
#check Nat.Prime.dvd_mul

/-! ## One-step prime-power allocation across coprime factors -/
#check Nat.succ_dvd_or_succ_dvd_of_succ_sum_dvd_mul
#check Nat.Prime.dvd_mul
#check Nat.Coprime.dvd_mul_left
#check Nat.Coprime.dvd_mul_right

/-! ## Prime-power allocation across coprime Lucas factors -/
#check Nat.eq_iff_prime_padicValNat_eq
#check Nat.prod_primeFactors_pow_factorization
#check Nat.pairwise_coprime_pow_primeFactors_factorization
#check Nat.dvd_iff_prime_pow_dvd_dvd
#check Nat.Coprime.dvd_mul_left
#check Nat.Coprime.dvd_mul_right
#check Nat.Coprime.pow
#check Nat.Coprime.pow_left
#check Nat.Coprime.pow_right

/-! ## Exceptional diagonal branch: exact p-adic square valuations -/
#check Nat.pow_dvd_iff_le_padicValNat
#check padicValNat.eq_zero_of_not_dvd
#check padicValNat_dvd_iff_le

/-! ## Multiplicative-order descent for the diagonal branch -/
#check orderOf_pow_dvd
#check orderOf_dvd_iff_pow_eq_one
#check orderOf_eq_card_of_forall_mem_zpowers

/-! ## Prime-power allocation and exact valuations -/
#check Nat.factorization_gcd
#check Nat.factorization_lcm
#check Nat.factorization_div
#check Nat.factorization_mul_apply_of_coprime
#check Nat.factorization_eq_of_coprime_left
#check Nat.factorization_eq_of_coprime_right
#check Nat.factorization_mul
#check Nat.factorization_pow
#check Nat.factorization_prime_le_iff_dvd
#check Nat.Prime.pow_dvd_iff_le_factorization
#check Nat.prod_factorization_pow_eq_self
#check padicValNat_dvd_iff_le
#check padicValNat.mul
#check padicValNat.prime_pow
#check padicValNat.div_pow
#check padicValNat_mul_pow_left
#check padicValNat_mul_pow_right
#check Nat.Prime.dvd_of_dvd_pow
#check Nat.minFac_prime
#check Nat.minFac_dvd
#check Nat.minFac_le_of_dvd

/-! ## Native Lucas primality and primitive-order criteria -/
#check lucas_primality
#check reverse_lucas_primality
#check lucas_primality_iff
#check orderOf_eq_of_pow_and_pow_div_prime
#check Nat.card_units_zmod_lt_sub_one
#check ZMod.isCyclic_units_prime
#check IsCyclic.exists_generator
#check orderOf_eq_card_of_forall_mem_zpowers
#check orderOf_dvd_iff_pow_eq_one

/-! ## Prime-field roots of unity -/
#check ZMod.rootsOfUnity_eq_top

/-! ## Exact quadratic root reconstruction (Vieta) -/
#check Polynomial.roots_quadratic_eq_pair_iff_of_ne_zero
#check Polynomial.aroots_quadratic_eq_pair_iff_of_ne_zero
#check Polynomial.roots_quadratic_eq_pair_iff_of_ne_zero'
#check Polynomial.aroots_quadratic_eq_pair_iff_of_ne_zero'

/-! ## Fixed-point field and Galois action interfaces -/
#check FixedPoints.subfield
#check FixedPoints.finrank_eq_card
#check FixedPoints.finrank_le_card
#check FixedPoints.toAlgAut_bijective
#check FixedPoints.toAlgAutMulEquiv
#check FixedPoints.toAlgAut_surjective
#check FixedPoints.minpoly_eq_minpoly
#check FixedPoints.minpoly.irreducible

/-! ## Fixed-field and quadratic-extension descent interfaces -/
#check IntermediateField.isSimpleOrder_of_finrank_prime
#check Subalgebra.isSimpleOrder_of_finrank_prime
#check AlgHom.mem_equalizer
#check Algebra.IsAlgebraic.algEquivEquivAlgHom
#check FiniteField.frobeniusAlgEquivOfAlgebraic
#check FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic

/-! ## Frobenius fixed-root descent through split polynomials -/
#check Polynomial.splits_iff_card_roots
#check Polynomial.Splits.mem_range_of_isRoot
#check Polynomial.Splits.roots_map_of_injective
#check FiniteField.roots_X_pow_card_sub_X
#check FiniteField.X_pow_card_sub_X_natDegree_eq
#check FiniteField.X_pow_card_sub_X_ne_zero

/-! ## Quadratic discriminant and separability interfaces -/
#check FiniteField.unit_isSquare_iff
#check FiniteField.isSquare_iff
#check Polynomial.separable_iff_derivative_ne_zero
#check Polynomial.Irreducible.separable
#check Polynomial.mem_roots
#check Polynomial.mem_roots'
#check Polynomial.card_roots_le_one_of_irreducible
#check Polynomial.roots_eq_zero_of_irreducible_of_natDegree_ne_one

/-! ## Quadratic-character and simple-extension degree interfaces -/
#check legendreSym.eq_pow
#check legendreSym.eq_one_or_neg_one
#check legendreSym.sq_one
#check legendreSym.eq_one_iff
#check legendreSym.eq_neg_one_iff
#check legendreSym.eq_zero_iff
#check IntermediateField.adjoin.finrank
#check IntermediateField.adjoin.finiteDimensional
#check IntermediateField.isAlgebraic_adjoin_simple
#check IntermediateField.adjoin.powerBasis
#check IntermediateField.adjoin.finrank
#check Polynomial.Irreducible.natDegree_dvd_finrank
#check IntermediateField.finrank_adjoin_simple_eq_one_iff
#check minpoly.degree_dvd


/-! ## Least-prime-factor order forcing (Lucas-Lehmer WX1 donor) -/
#check Nat.eq_prime_pow_of_dvd_least_prime_pow
#check Nat.minFac_sq_le_self
#check Nat.minFac_dvd
#check Nat.minFac_prime
#check orderOf_le_card_univ
#check Fintype.card_units_lt
#check Units.coeHom
#check Units.ext
#check ZMod.neg_one_ne_one


/-! ## Prime-divisor and least-prime-factor composite witnesses -/
#check Nat.exists_dvd_of_not_prime2
#check Nat.not_prime_iff_exists_dvd_lt
#check Nat.coprime_of_lt_minFac
#check Nat.gcd_eq_one_of_lt_minFac
#check Nat.Prime.not_coprime_iff_dvd
#check Nat.Prime.dvd_of_dvd_pow
#check Nat.Prime.mul_eq_prime_sq_iff
#check Nat.Prime.dvd_mul_of_dvd_ne


/-! ## Lucas-Lehmer quadratic-unit transfer interfaces -/
#check LucasLehmer.X.closed_form
#check LucasLehmer.X.card_units_lt
#check LucasLehmer.mersenne_coe_X
#check LucasLehmer.ω_pow_formula
#check LucasLehmer.ω_pow_eq_neg_one
#check LucasLehmer.ω_pow_eq_one
#check LucasLehmer.two_lt_q
#check LucasLehmer.sZMod_eq_s
#check LucasLehmer.residue_eq_zero_iff_sMod_eq_zero
#check LucasLehmer.lucasLehmerResidue
#check LucasLehmer.order_ω
#check LucasLehmer.order_ineq


/-! ## Fibonacci addition, fast-doubling and gcd transport -/
#check Nat.fib_add
#check Nat.fib_two_mul
#check Nat.fib_two_mul_add_one
#check Nat.fib_two_mul_add_two
#check Nat.gcd_fib_add_self
#check Nat.gcd_fib_add_mul_self
#check Nat.fastFibAux_eq
#check Nat.fastFib_eq

/-! ## Integer Fibonacci Cassini and Catalan identities -/
#check Int.fib_succ_mul_fib_pred_sub_fib_sq
#check Int.fib_add_sq_sub_fib_mul_fib_add_two_mul


/-! ## Pell quadratic-unit addition, subtraction and divisibility -/
#check Pell.pellZd_add
#check Pell.xn_add
#check Pell.yn_add
#check Pell.pellZd_sub
#check Pell.xz_sub
#check Pell.yz_sub
#check Pell.xy_coprime
#check Pell.y_mul_dvd
#check Pell.y_dvd_iff
#check Pell.xy_modEq_yn
#check Pell.ysq_dvd_yy
#check Pell.dvd_of_ysq_dvd
#check Pell.yn_modEq_a_sub_one
#check Pell.yn_modEq_two
#check Pell.xn_modEq_x2n_add
#check Pell.xn_modEq_x2n_sub
#check Pell.xn_modEq_x4n_add
#check Pell.xn_modEq_x4n_sub


/-! ## Small-index divisor and modular-to-divisibility interfaces -/
#check Nat.dvd_of_mod_eq_zero
#check Nat.modEq_zero_iff_dvd
#check Nat.dvd_prime
#check Nat.Prime.dvd_iff_eq
#check Nat.Prime.eq_two_or_odd
#check Nat.Prime.odd_of_ne_two
#check Nat.Coprime.mul_dvd_of_dvd_of_dvd
#check Nat.Coprime.pow
#check Nat.Coprime.pow_left
#check Nat.Coprime.pow_right
#check Nat.dvd_gcd
#check Nat.gcd_dvd_left
#check Nat.gcd_dvd_right
