import AttackOnTPC.ConjecturalFactorialAnalytic

set_option autoImplicit false
noncomputable section

open AttackOnTPC.ConjecturalClosure

namespace AttackOnTPC.ATierFactorialClosure

/-!
# A-Tier factorial/Liouville receiving surface

The convergence and exact positive-tail junction for the selected twin-prime
factorial series are theoremic in `ConjecturalFactorialAnalytic`.  The only
remaining analytical input is the explicitly named equivalence between
positive tails and Mathlib's standard `Liouville` predicate.  No TPC witness is
stored in this input package.
-/

structure AnalyticInput : Prop where
  model : TwinPrimeFactorialAnalyticModel

abbrev selectedValue : ℝ := twinPrimeFactorialValue

/-- The selected factorial constant is Liouville exactly when TPC holds,
conditional only on the visible analytical model. -/
theorem TPC_IFF_SELECTED_LIOUVILLE (I : AnalyticInput) :
    TwinPrimeConjecture ↔ LiouvilleApproximation selectedValue :=
  TPC_IFF_FACTORIAL_MODEL_LIOUVILLE I.model

/-- The same input turns a TPC witness into literal irrationality. -/
theorem TPC_TO_SELECTED_IRRATIONAL
    (I : AnalyticInput) (hTPC : TwinPrimeConjecture) :
    Irrational selectedValue :=
  TPC_TO_FACTORIAL_IRRATIONAL I.model hTPC

/-- The same input reaches Mathlib's formal Liouville transcendence theorem. -/
theorem TPC_TO_SELECTED_TRANSCENDENTAL
    (I : AnalyticInput) (hTPC : TwinPrimeConjecture) :
    Transcendental ℤ selectedValue :=
  TPC_TO_FACTORIAL_TRANSCENDENTAL I.model hTPC

/-- A proof-carrying factorial closure object, without asserting its
inhabitance. -/
structure FactorialClosure : Prop where
  input : AnalyticInput
  twinPrimes : TwinPrimeConjecture
  liouville : LiouvilleApproximation selectedValue
  irrational : Irrational selectedValue
  transcendental : Transcendental ℤ selectedValue

/-- Construct the full closure from its two honest inputs. -/
def factorialClosureOfInputs
    (I : AnalyticInput) (hTPC : TwinPrimeConjecture) : FactorialClosure :=
  { input := I
    twinPrimes := hTPC
    liouville := (TPC_IFF_SELECTED_LIOUVILLE I).mp hTPC
    irrational := TPC_TO_SELECTED_IRRATIONAL I hTPC
    transcendental := TPC_TO_SELECTED_TRANSCENDENTAL I hTPC }

#print axioms TWIN_PRIME_FACTORIAL_TERM_SUMMABLE
#print axioms FACTORIAL_TAIL_POSITIVE_IFF_STRICT_TWIN_TAIL
#print axioms TPC_IFF_SELECTED_LIOUVILLE
#print axioms TPC_TO_SELECTED_TRANSCENDENTAL

end AttackOnTPC.ATierFactorialClosure
