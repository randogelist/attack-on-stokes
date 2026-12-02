# Project CI routing

For this repository, route authorized Lean builds, declaration checks and kernel audits through the private `randogelist/test` GitHub Actions queue. Select the `leaner-e` pool. Run Lean, Lake and kernel audits exclusively inside the native Debian WSL2 distribution `Leaner` on E:. GitHub-hosted jobs may schedule work and report results. Local checkouts are for file preparation and static inspection. If the private pool is unavailable, retain the prepared work and report the obstruction. [Runner configuration](ci/environment.json) · [CI guide](ci/README.md)

Use the source revision, selector, Lean toolchain and dependency revisions specified for the authorized job. Record its runner, run URL and result. A build or cache restore establishes only the checks actually completed. Declaration checks, axiom audits and published binaries require evidence for their respective targets. [Evidence guidance](docs/FORMALIZATION.md)

The project workflow authority is [workflows-paradise](https://github.com/randogelist/workflows-paradise). Follow the adopted provider pin when one is recorded. Keep the existing project goal and verification requirements when resolving a runner route.
