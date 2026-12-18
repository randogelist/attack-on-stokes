# Conditional P-Admission Arithmetic Closure — CX admission register

**Target:** \`P_ADMISSION_ARITHMETIC_CLOSURE\`  
**Package:** \`BKQRH_OZI\`  
**Library:** \`FDSN_OZDI_TRANSFER_PreLean\`  
**Toolchain:** Lean 4.33.0  
**Status:** narrowed source prepared; native retry pending.

## 1. Conditional theorem

The target assembles the existing numerical equivalence
\[
\mathrm{OZDI}\iff\mathrm{PFA}
\]
with a relation-sensitive von-Mangoldt moment transfer and a finite
prime-row independence input.

The selected capstone remains conditional. It does not prove RH or either
of the two arithmetic CX inputs.

## 2. Explicit CX inputs

### Existing RH input

\`cx_classicalRH : ClassicalRH\` is the selected classical-RH CX.

### CX-PFA-01 — RH to relation-sensitive moment annihilation

\`cx_rh_to_canonical_moment_annihilation\` supplies:
\[
\mathrm{RH}\Longrightarrow
\forall P,\ P(Z)=0\Longrightarrow
\mathcal M_P(s)=0\quad(\Re s>1),
\]
where \(\mathcal M_P\) is the finite P-gradient combination of the
canonical logarithmic von-Mangoldt Dirichlet moments.

This is the principal unresolved analytic/arithmetic remainder.

### CX-PFA-02 — prime-row linear independence

\`cx_ozdi_prime_rows_independent\` supplies linear independence over
\(\mathbb C\) of the OZDI prime-coordinate rows
\[
p\longmapsto
\frac{(-\log p)^m}{p^{2k+3}}.
\]

This is the finite prime witness input used against the nonzero gradient
of a minimal relation.

## 3. Derived steps

The following are source-level theorems, not separate CX assumptions:

1. Canonical moment reconstruction from the pointwise L-series term
   identity and finite interchange.
2. Moment-transform annihilation implies vanishing of the associated
   Dirichlet coefficients by L-series uniqueness.
3. At primes, \(\Lambda(p)=\log p\ne0\), so the predecessor P-functional
   coefficient vanishes.
4. Prime-row independence detects a nonzero coordinate of the gradient
   of a nonzero minimal relation.
5. The prime coefficient identity identifies that row pairing with the
   same predecessor coefficient, giving a contradiction.
6. The existing structural equivalence yields P-functional annihilation.

The contradiction is applied only to the nonzero minimal relation
obtained from failure of OZDI. No false claim is made that every
nonminimal relation has nonzero evaluated gradient.

## 4. Corrected minimal prime-row adapter

\`FDSN_OZDI_PRIME_LIFT.PrimeLift\` has been reduced to the exact interface
needed by the P-admission target:
- OZDI logarithmic row definition on \`Nat.Primes\`;
- \`PrimeRowsIndependent\`;
- \`exists_prime_nonzero_gradient_row\`;
- \`coefficient_at_prime_predecessor\`.

The unused FDSN derivation and algebraic-independence adapters were removed
from this target. This eliminates their unrelated proof obligations and
their \`sorry\` warnings from the target dependency closure.

## 5. CI failure diagnosis and repair

The first native run was:
- request: \`p-admission-conditional-e01-r2\`;
- GitHub run: \`50326144025\`;
- worker: \`leaner-e-01\`;
- terminal exit: 1.

The run reached native compilation. It failed because:
1. PrimeLift had three source-level Lean errors in its row expression,
   existential contradiction proof and derivation adapter.
2. The PreLean library imported \`SelectedAXInputs\`, which imported the
   broad RemoteQQRH source packet and \`Mathlib\`; this expanded the target
   to thousands of unrelated modules with missing imports.

Repairs:
- PrimeLift is reduced to the minimal prime-row interface and its
  coefficient identity; the syntax and proof issues are corrected.
- AHVRMomentAdapter now imports the structural OZDI layer, not AX_main.
- MomentPrimeRecovery no longer imports SelectedAXInputs or RemoteQQRH.
- The RH-to-moment implication is kept as an explicit CX.
- The PreLean Lake library has one root,
  \`Framework.ConditionalAdmissionCheck\`, and only the exact required
  module globs.
- The PrimeLift library has only the \`PrimeLift\` root and glob.
- The broad RemoteQQRH package remains in the project for other targets,
  but is not in this conditional target's import closure.

## 6. Native target

\`\`\`
+FDSN_OZDI_TRANSFER.PreLean.Framework.ConditionalAdmissionCheck:leanArts
\`\`\`

Package:
\`BKQRH_OZI\`

Toolchain:
\`leanprover/lean4:v4.33.0\`

The check module runs \`#check\` and \`#print axioms\` on the canonical
moment reconstruction, coefficient recovery, minimal-relation receiver,
PFA capstone and OZDI capstone.

Expected project-specific assumptions:
1. \`cx_classicalRH\`;
2. \`cx_rh_to_canonical_moment_annihilation\`;
3. \`cx_ozdi_prime_rows_independent\`.

A successful native build must still be followed by inspection of the
actual \`#print axioms\` output for \`sorryAx\` and unexpected project
assumptions. A work-pass is not final certification.

## 7. Scope qualification

The moment data here is the ordinary logarithmic von-Mangoldt Dirichlet
family. Its identification with the external AHVRPNT principal spectral
moment/zero-counting reconstruction remains a separate integration
obligation. This CI target does not claim that spectral identification.

The unconditional implication RH -> PFA remains open. No CX is promoted
to BX or AX by conditional formalization or a successful build.
