# port-base — uniform odd-zeta irrationality port

Target: A-Tier candidate, native work-check stage only.
Upstream: https://github.com/CoolRmal/odd-zeta-irrationality/tree/4a9a71ccbd1d7ef229bf149e56f3f8d6c53416eb
Upstream toolchain: Lean 4.35.0-rc3, Mathlib 3cb72cfd416d1b5ec4b930d67648ef036a5df24f.
Port toolchain: Lean 4.33.0, repository NativeMathlib433.
License: Apache-2.0; retain upstream file notices and license. The pinned original configuration and documents are under provenance/.

The proof sources keep upstream module names, namespace, and source hierarchy.
Challenge.lean and Challenge6r.lean (statement stubs with sorry) are intentionally excluded; Solution.lean and Solution6r.lean are the actual proof entrypoints. No upstream CI workflow is copied or executed. No new global research axiom is authorized.

Initial native checks: isolated arithmetic, PNT, analytic foundations and rational numerical intervals. Subsequent dependency fronts: DeltaGrowth / Saddle / Saddle2, finite and large family certificates, Final.Family, Solution6r, cofinal index transport, project adapter.
The native requests use only explicitly assigned workers 01–04 and separately authorized worker 07, private Test scheduling, persistent E: dependencies, and immutable commit bindings. The original source and port changes are distinguished in provenance. No native result, final certification, database admission or binary publication is claimed merely by vendoring sources.

Endpoint: forall N : Nat, exists k >= N, Irrational (oddZetaSequence k).
The strict-tail adapter chooses r=2*N+3 (including N=0) and proves N<k<=6*N+7. It deliberately avoids an extra Apéry dependency. No claim is made about irrationality of every individual odd value or a source-faithful Pearson determinant family.

See [REMOTE_INTEGRATION.md](REMOTE_INTEGRATION.md) for the separate !PORT! scope.
