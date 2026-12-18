# FDSN_ARITHMETICS — PRELEAN admission audit

Target: `FDSN_ARITHMETICS`  
Package: `FdsnArithmetics`  
Root: `FDSN_ARITHMETICS.main`  
Toolchain: Lean 4.33.0 / pinned Mathlib 4.33 dependency  
Branch: `main`  
Native execution: NOT PERFORMED

## 1. Public theorem inventory

| Layer | Public endpoint | Mathematical content |
|---|---|---|
| Prime derivation | `FDSN_ARITHMETICS_PRIME_DERIVATION`, `primeDerivation`, `primeDerivation_leibniz`, `primeDerivation_extract` | Chosen prime-indexed derivation family with Leibniz law and p-th coefficient extraction |
| Generic criterion | `FDSN_ARITHMETICS_PRIME_CRITERION` | Prime-coordinate linear independence implies algebraic independence |
| FDSP₂ rows | `FDSN_ARITHMETICS_FDSP2_PRIME_ROWS` | Concrete prime-row linear independence |
| Arithmetic algebra | `FDSN_ARITHMETICS_FDSP2_ROW_ALGEBRAIC_INDEPENDENCE` | Algebraic independence of the FDSP₂ rows in the convolution algebra |
| Germ application | `FDSN_ARITHMETICS_FDSP2_GERMS` | Full FDSP₂ germ-family algebraic independence |
| Relative field | `FDSN_ARITHMETICS` | Full jet-family independence over the FDSP₂ coefficient field |
| Zeta specialization | `FDSN_ARITHMETICS_ZETA` | Untwisted specialization |
| Character specialization | `FDSN_ARITHMETICS_CHARACTER` | Fixed primitive-character specialization |
| Finite consequence | `FDSN_ARITHMETICS_FINITE_RELATIVE_RANK` | Relative transcendence-degree lower bound n |

The prime derivation endpoint is:

```
∃ D : ArithmeticFunction ℂ →ₗ[ℂ] ArithmeticFunction ℂ,
  (∀ f g, D (f * g) = f * D g + g * D f) ∧
  (∀ f, D f 1 = f p)
```

The generic criterion is:

```
LinearIndependent ℂ (fun i (p : Nat.Primes) => f i p.val)
  → AlgebraicIndependent ℂ f
```

## 2. Layered source map

- `main.lean`: imports all FDSN layers.
- `Spine/PrimeDerivations.lean`: exposes `primeLeibniz`.
- `Spine/ArithmeticCriterion.lean`: exposes
  `algebraicIndependent_of_primeCoefficients`.
- `Spine/FDSP2Application.lean`: exposes
  `prime_rows_independent`, the row-level criterion application, and
  `family_independent`.
- `Spine/RelativeRank.lean`: applies the parent fraction-field theorem
  `fraction_independent` to the named FDSN germ endpoint.
- `Spine/FiniteRank.lean`: restricts the full independent family to
  `Fin n` and applies Mathlib's cardinality bound.
- `Spine/AxiomAudit.lean`: imports the canonical root and prints the axiom
  dependencies of every public endpoint. It is an audit module, not imported
  by `main.lean`.

The parent source dependency chain is:

```
PrimeLeibniz
    ↓
PrimeCriterion
    ↓
Family
  ├─ Collection
  ├─ Lags
  ├─ OrdinarySeparation
  └─ Realization
    ↓
Field
    ↓
FDSN relative-rank layer
```

The transitive analytic chain also includes Labels, Characters, Ordinary,
Mixed, Weight, PrimeBoundary, Modes, ModeSeparation, Remainder, Recurrence,
Dilations, Uniqueness, and their imported Mathlib modules.

## 3. Explicit hypothesis audit

The FDSN theorem family has only the displayed ordinary parameters:
- a twist `ω`;
- an integer base `b` with `2 ≤ b`;
- a real parameter `σ`;
- a code `c : FrontdoorCode b σ`, whose subtype carries
  `Admissible b σ c.val`.

The proof uses `generated_domain`, `prime_rows_independent`,
`family_independent`, and `fraction_independent`.

Important imported source boundary: `Characters`, `Ordinary`, and
`Mixed` import `FRONTDOOR_SPECIALISATION_2.Endpoint_uncompiled` for
primitive-character and Dirichlet-series definitions. That file also
contains a separate public theorem whose hypotheses include deformed-series
summability and finite-relation-fiber assumptions. Those hypotheses are
not parameters of the FDSN theorem family and that theorem is not invoked
by this proof chain. The FDSN chain instead uses the parent FDSP₂
prime-row and analytic germ proofs.

No RH, GRH, Schanuel, Ax-Schanuel, or odd-zeta conjecture appears as an
explicit premise in the FDSN theorem signatures.

## 4. Static source checks

- The exact FDSN root, five proof layers, and separate axiom-audit module are present.
- The old `RelativeRank_uncompiled.lean` duplicate root has been removed.
- The Lake library `FdsnArithmetics` points to
  `FDSN_ARITHMETICS.main` and includes `FDSN_ARITHMETICS.Spine.+`.
- Existing default target remains `FamilyCertificate`.
- No `sorry`, `admit`, or explicit `axiom` declaration was found in the
  reviewed FDSN Lean proof files.
- Namespace closure was checked and corrected in
  `Spine/RelativeRank.lean`.

These are static repository checks only. They do not prove successful Lean
elaboration, absence of imported axioms, or kernel acceptance.

## 5. Native elaboration risks

1. Confirm all wrapper theorem signatures elaborate against the exact
   imported parent declarations.
2. Confirm `FDSN_ARITHMETICS_PRIME_DERIVATION` infers the expected
   `ArithmeticFunction ℂ` and `Nat.Primes` instances.
3. Confirm `FDSN_ARITHMETICS_PRIME_CRITERION` universe and implicit index
   inference.
4. Confirm the FDSP₂ application wrappers preserve the implicit
   `b, σ, c` arguments and admissibility instance.
5. Confirm the dependent `IsDomain` let-instance is coherent between
   `Generated`, `coefficientField`, and `Ambient`.
6. Confirm `AlgebraicIndependent.cardinalMk_le_trdeg` receives the
   required `Nontrivial` coefficient-field instance and the simplification
   `Cardinal.mk (Fin n) = n`.
7. Confirm Lake root/glob resolution and cached import compatibility for
   the complete transitive dependency closure.
8. Compile `Spine/AxiomAudit.lean`; inspect every `#print axioms` result,
   distinguishing approved Lean foundations (e.g. `propext`, `Quot.sound`,
   `Classical.choice`) from any unexpected project-specific axiom.

## 6. Parent evidence discrepancy

The current parent file
`FDSP2_HYPERTRANSCENDENCE/main.lean` explicitly says it has not been
submitted to a worker. Earlier documentation reported a historical R4
native pass. Until the exact request-bound receipt and its source commit
are reconciled, treat parent native verification as UNKNOWN for this
admission. Do not infer it from README history or cache presence.

## 7. Admission decision

PRELEAN package is structurally prepared for a scoped native elaboration
attempt, subject to the operational gate below. The target is not yet
A-Tier and no compile pass is claimed.

The current provider contract says the production coordinator is not
connected and native Lean execution remains blocked pending an independently
verified and authorized E-worker integration. Therefore no request has been
submitted and no worker state is inferred. Admission to a live compile is
blocked until that operational authorization/integration is resolved.

After an authorized native result, correct any diagnostics on the same
single project branch, resubmit as a new immutable request bound to the new
source commit, then perform the exact target and axiom audit. A work pass
alone is not final certification.
