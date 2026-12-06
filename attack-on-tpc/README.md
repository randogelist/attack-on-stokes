# attack-on-tpc

Lateral AHVRPNT–GP–GGH arithmetic research track; the frozen MMSM project goal is unchanged.

**Source:** [AttackOnTPC.lean](AttackOnTPC.lean).
Research notes and the buildable Lean package share this directory.

## Consecutive conjectural closures

The active construction attaches equivalent closure statements to the literal
twin-prime goal and continues to the existing ordered AHVRPNT anchor:

TPC ↔ exact trace growth ↔ unified certificate ↔ Gram certificate ↔ HXY
↔ moment-edge saturation ↔ cofinal spectral pairs ↔ ordered project closure.

[CONJECTURAL_CLOSURE_CHAIN.md](CONJECTURAL_CLOSURE_CHAIN.md) records the
definitions, the hypotheses for each adjacent bridge, and the next analytical
attachments. The canonical arithmetic chain is assembled in
[ConjecturalClosureCore.lean](AttackOnTPC/ConjecturalClosureCore.lean).
[ConjecturalClosureProject.lean](AttackOnTPC/ConjecturalClosureProject.lean)
attaches the actual project anchor with explicit reconstruction hypotheses.
[ConjecturalClosureAdmitted.lean](AttackOnTPC/ConjecturalClosureAdmitted.lean)
isolates two successive conjectural bridges: reconstruction, then shifted-pair
closure using that reconstruction. The final admitted wrapper also uses the
existing standing AHVRPNT admission.

Initial native work target: `+AttackOnTPC.ConjecturalClosureAdmitted:leanArts`, on the
already assigned worker `leaner-e-12`. This is prepared conditional source;
native verification is pending.

## Existing project axiom attachments

[PROJECT_AXIOM_CLOSURE_ATLAS.md](PROJECT_AXIOM_CLOSURE_ATLAS.md) continues the
chain through finite and ordered Weil margins, rate-free weighted correlation,
and a numerical joint certificate for twin-trace closure and project zero loss.
It connects the actual registered QQRH, HXY, PLSI, arithmetic-resolvent, Cayley,
HVR transport, inverse-energy, Hardy, Gram, Jensen, and finite-arithmetic
endpoints on their exact selected objects.

The four new modules introduce no new research axiom. Existing anchor
summability and window-matching admissions supply the earlier reconstruction
interface; existing shifted-pair admissions supply terminal witnesses.
The joint certificate is equivalent to TPC together with the selected
family's GrandRH, and becomes TPC-equivalent under that registered project
endpoint. The stronger signed-arc route retains actual Dirichlet GRH as an
explicit input.

Current native work target:
`+AttackOnTPC.ConjecturalClosureProjectAxioms:leanArts`, on `leaner-e-12`.
The target contains dependency-report commands and imports the extension
modules directly. Source is prepared; native verification is pending.

## Conditional receiving endpoint

`AttackOnTPC.AHVRPNT_GP_GGH_TPC` imports the literal AHVRPNT sharp-cutoff proposition and its prime and zero statistics from `LanglandsAssembly.AHVRPNTSharpCutoffClosure`.

- Actual primes: Mathlib `Nat.Prime`, with cofinal pairs (n,n+2).
- Exact arithmetic GP/GGH diagonal saturation equivalences; no claim that the full NSE operator theory has been transferred or that essential-norm theorems are yet formalized.
- Actual modulus-one AHVRPNT finite/zero readouts with the continuous principal correction; compact dual tests include the n^sigma scaling.
- The general receiver exposes finite dual inversion and a moving-test margin. For the selected logarithmic dual tests, `LOGARITHMIC_FINITE_DUAL_INVERSION` supplies a proof body for the first input. The coordinate-margin provider remains an explicit analytical input; fixed-test convergence by itself does not control this family.
- A coordinatewise error lower bound controls the shifted prime-only product. The error includes the difference from von Mangoldt, thereby accounting for proper prime powers without asserting an unproved density estimate.
- Cofinal positive tail margin suffices; no Hardy–Littlewood asymptotic is needed.

This is a qualitative, tail-local refinement of the earlier normalized global spectral-margin candidate. The earlier global asymptotic sufficient condition is not formalized in this module.
No new axiom or sorry is introduced in the root receiving module. The imported project contains admitted axioms; AHVRPNT is an explicit hypothesis there. `AHVRPNT_GP_GGH_TPC_ONE_PROVIDER` specializes the receiver to the logarithmic dual tests and leaves the coordinate-margin provider open. No native work pass or final certification is claimed by this source publication.

Package: `attack-on-tpc`; native target: `+AttackOnTPC:leanArts`.
