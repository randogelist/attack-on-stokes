# FDSN_OZDI_PRIME_LIFT — PreLean package

Status: PRELEAN_STATIC_REVIEWED_UNCOMPILED.
Package: BKQRH_OZI.
Lake library: FDSN_OZDI_PRIME_LIFT (opt-in).
Root: FDSN_OZDI_PRIME_LIFT.main.
Admission module: FDSN_OZDI_PRIME_LIFT.AdmissionCheck.
Toolchain: Lean 4.33.0.
Mathlib pin: db584cd6d46c92f209a44c0f1c829460d327499d.
Default targets unchanged.

## Files

- main.lean — public root.
- PrimeLift.lean — arithmetic-row and FDSN derivation adapter.
- AdmissionCheck.lean — worker-side #check and #print axioms harness.
- README.md — package overview.
- FDSN_OZDI_PRIME_LIFT_B-TIER.txt — derivation and endpoint map.

## Dependency chain

- CX_01_OZDI.Spine.S02b_Separation supplies Index, Poly, gradient,
  coefficient, and gradient_mem_vars through its imports.
- FDSN_ARITHMETICS.Spine.PrimeDerivations supplies the selected
  primeDerivation and primeDerivation_extract.
- FDSN_ARITHMETICS.Spine.ArithmeticCriterion supplies the generic
  prime-coordinate algebraic-independence criterion.
- FDSP2_HYPERTRANSCENDENCE.Spine.PrimeLeibniz and PrimeCriterion
  supply the parent construction imported transitively.

The BKQRH_OZI Lake opt-in library explicitly registers the new
PrimeLift and AdmissionCheck modules and the four FDSN parent source
modules. It does not import the FDSN relative-rank layer.

## Exported declarations

- ozdiArithmeticRow
- PrimeRowsIndependent
- arithmeticRows_algebraicIndependent
- exists_prime_nonzero_gradient_row
- gradientArithmeticFunction
- primeDerivation_gradient_extract
- ozdiArithmeticRow_at_prime
- coefficient_at_prime_predecessor
- primeDerivation_eq_ozdiCoefficient
- exists_prime_derivation_detects_gradient

The exact transport identity is

  primeDerivation p (gradientArithmeticFunction P) 1
    = coefficient P (p.val - 1).

Prime-row independence remains an explicit provider. The
least-first-index / greatest-log-degree asymptotic proof is not
encoded in this PreLean module yet.

## Static review

- Added explicit open scoped BigOperators.
- Verified that the four imported FDSN source modules exist at the
  current main revision and their declared namespaces match the
  imports and opened namespaces.
- Verified that the FDSN criterion has the expected type:
  prime-row LinearIndependent -> AlgebraicIndependent over
  ArithmeticFunction ℂ.
- Verified that the derivation extraction declaration has type
  primeDerivation p f 1 = f p.val.
- Verified that the OZDI coefficient uses the shifted argument
  n+1, so at n=p-1 the row argument is exactly p.
- Verified that the worker admission module checks each public
  declaration and requests axiom reports for the main transport
  theorems.
- Verified that the Lake library is opt-in and defaultTargets remains
  ["BKQRH_OZI"].

## Static risks still requiring native diagnostics

1. Lean elaboration of the ArithmeticFunction constructor and its
   zero-value proof.
2. linearIndependent_iff' finite-support coercion in the witness
   theorem.
3. LinearMap map_sum/map_smul simplification in the derivation
   extraction proof.
4. Prime subtype property lemma names and casts in
   coefficient_at_prime_predecessor.
5. Lake resolution of all transitive FDSP2 imports in the consuming
   BKQRH_OZI package.

No Lean parser, elaborator, Lake build, kernel check, or axiom
inspection was run during this static review.

## Admission command target

  +FDSN_OZDI_PRIME_LIFT.AdmissionCheck:leanArts

Worker intended: leaner-e-01.
A request must bind the exact current attack-on-stokes commit,
package BKQRH_OZI, target above, and worker leaner-e-01.
Do not infer compilation success from source publication.

Remaining status:
- PL-01 prime-row linear independence proof: WX.
- PreLean source assembly: complete.
- Native work pass: pending.


## Equivalence-oriented PreLean extension

Added Equivalence.lean and imported it from the public main.lean.
The opt-in Lake glob includes the new module. AdmissionCheck.lean
now checks and audits the equivalence declarations.

Two genuine equivalences are assembled:

  PrimeRowsIndependent
    ↔ PrimeWitnessComplete
    ↔ PrimeWitnessProperty

and

  OZDI.Statement ↔ FunctionalAnnihilation.

The bridge between the two is the one-way implication
PrimeRowsIndependent -> gradientDetection, with exact coefficient
transport D_p(G_P)(1)=b_P(p-1).

Logical boundary: do not claim PrimeRowsIndependent ↔ numerical OZDI
or gradientDetection ↔ FunctionalAnnihilation. Gradient detection
alone is compatible with a numerical relation; the separate
P-functional annihilation receiver supplies the contradiction.

The equivalence extension is PREPARED_UNCOMPILED. The previous
native work pass for the original prime-lift source does not cover
this new revision or these new declarations.

Static review required before submission:
- inspect the exact linearIndependent_iff' binder shape;
- verify function extensionality and Pi scalar simplification;
- inspect the classical contradiction conversions;
- verify namespace qualification and root imports;
- then submit the exact current commit to leaner-e-01 and inspect
  all declaration-level axiom reports.

Native target:
  +FDSN_OZDI_PRIME_LIFT.AdmissionCheck:leanArts

Remaining WX endpoints: 1


## Relation-sensitive receiver equivalence added

Equivalence.lean now defines FDSNRelationAnnihilation:

  ∀ P, Relation(P) ->
    ∀ p : Prime, D_p(G_P)(1)=0.

Under PrimeRowsIndependent it proves:

  FDSNRelationAnnihilation
    ↔ FunctionalAnnihilation
    ↔ OZDI.

More precisely, the adjacent theorem declarations are:
- fdsnRelationAnnihilation_iff_functionalAnnihilation
- fdsnRelationAnnihilation_iff_OZDI

The first equivalence uses:
- prime-row independence and the finite prime-witness theorem;
- exact transport D_p(G_P)(1)=b_P(p-1);
- coefficient-zero recovery from FunctionalAnnihilation.

The second composes the first with the previously native-work-passed
OZDI iff FunctionalAnnihilation theorem.

Logical scope: FDSNRelationAnnihilation is the relation-sensitive
OZDI specialization of the FDSN prime derivations. It is not the
generic FDSN_ARITHMETICS theorem. The equivalence is conditional on
PrimeRowsIndependent, whose analytic proof remains WX.

AdmissionCheck.lean now checks and prints axioms for both new
equivalence declarations. This revision remains uncompiled and must
receive a fresh request-bound native work check. The previous
FDSN_OZDI_TRANSFER native work pass does not cover these changes.

