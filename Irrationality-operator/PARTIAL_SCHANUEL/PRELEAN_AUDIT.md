# PARTIAL_SCHANUEL — prelean static audit

Branch: main  
Target: PARTIAL_SCHANUEL  
Mode: source preparation / static inspection only  
Lean execution: not performed  
Native worker: not assigned

## 1. Source modules

The opt-in Lake library PartialSchanuel contains:
- Core_uncompiled.lean
- AxBridge_uncompiled.lean
- Specialization_uncompiled.lean
- Main_uncompiled.lean

The existing default target remains FamilyCertificate.

## 2. Static source checks performed

The four source files were read back from main. Their import chain is:

  FDSP2_HYPERTRANSCENDENCE.main
    -> PARTIAL_SCHANUEL.Core_uncompiled
    -> PARTIAL_SCHANUEL.AxBridge_uncompiled
    -> PARTIAL_SCHANUEL.Specialization_uncompiled
    -> PARTIAL_SCHANUEL.Main_uncompiled

The source was inspected for missing sigma parameters, branch-domain consistency, branch-label injectivity, empty finite index sets, specialization-domain hypotheses, namespace closure, import order, sorry, admit, and global research axioms.

No sorry, admit, or global research axiom declaration was found in the four Lean source files. This is a textual static check, not a Lean parser/elaborator check.

## 3. Mathematical corrections retained

### 3.1 Common domain

For h_k = rho log rho + 2 pi i k rho, the common domain is

  D_rho = {s : C | 1 < Re(s) + rho log rho}.

The specialization theorem is only stated for points in this domain.

### 3.2 Nonempty finite index sets

The |I|+1 lower bound is only required for nonempty finite I. The empty set cannot satisfy a positive lower bound.

### 3.3 Finite independent subfamily

Ax gives a transcendence-degree lower bound for the 2|I| analytic observations. The formal bridge must select |I|+1 independent observations. It must not assert independence of all f_k and exp(f_k).

### 3.4 One common exceptional set

The numerical specialization provider records a single exceptional set for all nonzero rational polynomial tests on selected finite analytic subfamilies, all nonzero rational linear combinations of branch functions, and all finite branch-index sets.

## 4. Remaining mathematical/formal obligations

### PS-A — Ax theorem authentication

The AxFiniteObservationProvider is currently an explicit conditional provider. It is not a formalization of Ax's theorem.

Required:
1. Pin the exact theorem statement from Ax's 1971 paper.
2. Check the precise differential-field hypotheses and rank term.
3. Build the meromorphic/differential-germ field on the common domain.
4. Prove its constant field is C.
5. Prove the branch functions are Q-linearly independent modulo C.
6. Apply Ax and derive the finite |I|+1 analytic independence subfamily.

No matching Ax theorem was located in the inspected FDSP₂ source or searched Mathlib index. No placeholder axiom is permitted.

### PS-S — specialization theorem

The NumericalSpecializationProvider is also an explicit conditional provider, not a proof of generic specialization.

Required:
1. Formalize nonzero holomorphic functions having discrete zero sets on a connected open domain.
2. Establish countability of those zero sets in the second-countable complex plane.
3. Establish countability of rational polynomials in each finite number of variables.
4. Assemble the countable union over finite I and polynomial tests.
5. Add rational-linear-relation zero sets to the same union.
6. Prove the resulting exceptional set is countable and contained in D_rho.

### PS-C — countable endpoint

PARTIAL_SCHANUEL_unbounded_finite_rank derives arbitrarily large finite algebraically independent observation subfamilies from the conditional finite theorem.

The exact equality of transcendence degree with aleph_0 still needs a formal countable-generation upper bound and the corresponding cardinal/transcendence-degree API, or an explicitly defined equivalent endpoint. Do not label the equality Lean-proved until this is supplied.

## 5. Evidence status

- Branch identities and source-level branch subfamily extraction: prepared source.
- Ax differential theorem application: open provider.
- Numerical specialization: open provider.
- Conditional capstone: prepared source.
- Lean parser/elaborator/build: not run.
- Native E-worker submission: not performed.
- Kernel audit/final certification: not performed.

This audit records source preparation only. It does not promote FDSP₂ evidence or the PARTIAL_SCHANUEL endpoint.

## 6. Differential-field route

[AX_DIFFERENTIAL_FIELD_DESIGN.md](AX_DIFFERENTIAL_FIELD_DESIGN.md) now records a concrete candidate: holomorphic germs on sufficiently far-right half-planes, the identity-theorem domain argument, quotient-field construction, induced derivative, quotient-rule extension, and constant-field identification. These remain unformalized obligations. The current Ax provider still bundles them and the external Ax theorem; it does not discharge them.

The safe numerical lower bound remains `|I|+1`, using only the one-derivation rank-one consequence. No `2|I|` conclusion is asserted.


## 7. Superseding native build evidence and frozen bridge protocol

The four conditional source modules were subsequently compiled successfully on `leaner-e-01` in run #1657, request `partial-schanuel-ax01-ba8caec-e01-r6`, with native exit code zero. This supersedes the earlier statements above that the Lean parser/elaborator/build had not been run. The build checked the conditional source assembly only; it did not prove the Ax or specialization providers.

The six frozen closure bridges, their exact requirements, and the `!=!` evidence rule are recorded in [BRIDGE_REGISTER.md](BRIDGE_REGISTER.md). All six remain OPEN. No `!=!` signal has been issued.
