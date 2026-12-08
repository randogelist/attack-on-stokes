# AX02 frozen closure contract

User-approved criteria:
1. All five AX02 sub-axioms have theorem-backed Lean discharges.
2. The existing conditional subspine assembles those proofs.
3. The exact ax02_native theorem has no unresolved mathematical premises.
4. The exact unconditional endpoint compiles on assigned worker leaner-e-02.
5. No proof placeholders or additional research assumptions remain.

Status: AX02_CLOSED for exact source 4832063afad10712d17df3f38d05809f0b6e5b85.
All five local closure criteria are satisfied by the matching native compiler
work-pass and dependency report. See AX02_CLOSURE_EVIDENCE.json.

Exact theorem: NumberTheory.FrontdoorSpecialisation2.ax02_native :
AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION

The source now supplies the five theorem-valued premises:
ax02_sub01_native, ax02_sub02_native, ax02_sub03_native,
ax02_sub04_native, ax02_sub05_native. The root calls ax02_of_subaxioms.
The fourth and fifth discharges receive the exact local premise types
rather than the stronger initial coefficient equality interface.
All original theorem names are preserved. No change to the frozen
AX02 proposition or the conditional subspine. After the matching native success, the local public facade imports the
unconditional provider. The facade itself has a separate work-check target;
the shared FDSP_2 capstone has not been edited.

Native work-check:
package: Irrationality-operator
target: +FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.NativeWorkCheck_uncompiled:leanArts
worker: leaner-e-02
provider: 286f544daf68c3dbb0aba5f3493f105d92157d78
foundation: Lean 4.33.0 / Mathlib db584cd6d46c92f209a44c0f1c829460d327499d

The work-check module imports the exact unconditional root and requests a
native compiler dependency report for ax02_native. Successful compilation
and the matching report must support the five closure criteria before
AX02_CLOSED. Native work-check is distinct from final certification,
database admission, and published binary. No project goal or provider-pin
change, no local Lean/Lake/kernel execution, no explicit hashing.

## Public integration

The existing source theorem is exposed by SUB_PACKAGE_MAIN.lean without
rewriting any of its five discharge proofs. The exact integration check is
+FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.PublicWorkCheck_uncompiled:leanArts.
The public integration work-check passed on exact source
6ae13edd4a81cba4fbb5399fe36367324ffdea7c, worker leaner-e-02, run
48150125339 / job 147774831094 / attempt 1, exit 0. Its dependency report
contains only propext, Classical.choice, Quot.sound. See the evidence JSON.
This records a scoped native work pass, not final certification.
