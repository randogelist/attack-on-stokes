# Ramanujan endpoint provider

This isolated package registers the abstract conditional receiving theorem

```lean
AttackOnRamanujan.AHVRPNT_QQRH_RAMANUJAN_ENDPOINT
```

for native compilation through the already-authorized `attack-on-stokes` Test/E: route.

## Provenance and evidence boundary

- Consumer project: `randogelist/attack-on-ramanujan`.
- Consumer source candidate: `Endpoint/RamanujanEndpoint.lean` at commit `89cdd7c2865ed8ff9aea8295c710974375421592`.
- Provider role: compile-check the abstract endpoint while the private Test token lacks access to the consumer repository.
- Lean: `4.33.0`.
- Mathlib: `db584cd6d46c92f209a44c0f1c829460d327499d`.
- The package imports no Navier–Stokes theorem.
- A successful build establishes only a native work pass for this provider declaration.
- It does not establish source identity with future consumer revisions, construct the AHVRPNT or QQRH bridges, certify axioms, or prove Ramanujan unconditionally.

Build target:

```text
+RamanujanEndpoint:leanArts
```
