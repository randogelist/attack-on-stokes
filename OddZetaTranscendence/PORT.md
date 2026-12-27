# Odd zeta transcendence for Lean 4.33.0, revision 2

**PreLean.** The source is prepared for the project's native 4.33.0 foundation. No Lean compilation, axiom report or kernel verification has been performed on this port.

## Package layout

The folder OddZetaTranscendence belongs at the root of attack-on-stokes alongside LeanCutout. This package uses the same relative dependency as OZDI_asym. The existing NativeMathlib433 foundation is required and is not copied into this archive.

| Item | Selection |
|---|---|
| Toolchain | leanprover/lean4:v4.33.0 |
| Foundation | ../LeanCutout/NativeMathlib/Mathlib433 |
| Mathlib | db584cd6d46c92f209a44c0f1c829460d327499d |
| Lake target | +OddZetaTranscendence.main:leanArts |
| Declaration | OddZetaTranscendence.all_odd |
| Type | OddZetaTranscendence.Statement |

The package includes the [Hoffman independence proof](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean#L10-L17) and all its local Lean imports. It retains the full proof as a dependency. The earlier conditional deduction in OZDI_asym is not an input. Transcendence of the coordinate at some j follows from algebraic independence. Restricting scalars gives transcendence over the rationals. Substituting k = j + 1 gives every positive index. Cofinality then follows by taking k = N + 1 at cutoff N.

## Revision 2

- The endpoint library now uses `OddZetaTranscendence.*` so [Lake 4.33](https://github.com/leanprover/lean4/blob/v4.33.0/src/lake/Lake/Config/LeanLibConfig.lean#L127-L130) includes the root module and its submodules. Every local source path matches exactly one of the two library globs.
- Five arithmetic files now use the 4.33 [nonarchimedean inequalities](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Order/Ring/IsNonarchimedean.lean). The cast bounds use the homomorphism instances. The proof of the dominant summand identity reverses the negation equality required by that version.
- Nine files now use the existing exponent-first [multivariate coefficient function](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/MvPolynomial/Basic.lean). The added abbreviation with the same name was removed. For example, the coefficient tuple supplied to a height is written as `fun m => MvPolynomial.coeff m f`.
- The statement, coordinate proof, endpoint proof and intended axiom checks are unchanged from revision 1.

## Changes relative to the 4.34.1 source

The original 705 upstream files come from [openai/math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean) under Apache 2.0. The original LICENSE is included. Each of the 207 modified source files is marked at the top. The other 498 files are unchanged. The change record in port-changes.json gives the reference revision and ordered edits. All 705 ported files were reconstructed from that revision and those edits and compared with the packaged text.

- Six import paths were adjusted in 18 import lines. The basic real, complex and finite-type modules live under Mathlib.Data in this version. The seminorm module is Mathlib.Analysis.Seminorm.
- The [Lean conditional lemma renaming](https://github.com/leanprover/lean4/pull/14501) was reversed in 435 uses of ite_eq_left, ite_eq_right, dite_eq_left and dite_eq_right. A further 37 uses of ite_true and ite_false use the more general if_true and if_false statements from 4.33.
- The earlier ordered-product lemma names, multivariate monomial product, category-of-elements projection, dependent-pair object fields and subtype morphisms are used.
- PowerSeries.derivative takes the coefficient ring explicitly in this revision. Four files now pass it explicitly.
- The two missing substitution identities were proved locally in the draft of Groups/Structure/NilExp.lean, keeping their original statements. The derivation below uses the [4.33 logarithm](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/RingTheory/PowerSeries/Log.lean), [chain rule](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/RingTheory/PowerSeries/Derivative.lean) and [substitution API](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/RingTheory/PowerSeries/Substitution.lean).

### Formal power series argument

In $\mathbb Q[[X]]$ put $L=\log(1+X)$ and $E=\exp X-1$. The coefficient of $X^n$ in $L'$ is $(-1)^n$. Thus $L'(1+X)=1$ where the left side means the product of $L'$ and $1+X$. Substitution of $E$ in this product gives $(L'\circ E)\exp X=1$. By the chain rule $(L\circ E)'=1$, and its constant coefficient is zero. Hence $L\circ E=X$.

Since $L$ has zero constant coefficient and unit linear coefficient, its formal substitution inverse $I$ satisfies $I\circ L=X$. Associativity gives $E=(I\circ L)\circ E=I\circ(L\circ E)=I$. Therefore $E\circ L=X$.

## Static evidence and limits

The [project source pins](https://github.com/randogelist/attack-on-stokes/blob/f8d8a77b50cdba23f739e2329d3116f1356ebcae/LeanCutout/NativeMathlib/Mathlib433/SOURCE_PINS.json) identify the existing Mathlib installation. All 507 distinct external Mathlib imports have matching paths in that foundation and the pinned Mathlib repository. The three Lean imports exist at v4.33.0. The graph in source-inventory.json contains all 708 project and upstream modules in dependency order. Every upstream-to-upstream import is preserved. The frozen definition and the projection file are byte-for-byte unchanged.

The main file includes an independent type check against the literal formula. Its command requests the transitive axiom lists of the imported theorem, the projection, the endpoint and its corollary. It is designed to reject any dependency outside propext, Classical.choice and Quot.sound, including sorryAx. That command has not run. It does not replace independent certification.

Static review cannot guarantee elaboration across versions. In particular type inference, simp, transitive dependencies and resource usage require native compiler diagnostics. The original 4.34.1 package remains separate. The [Lean 4.34 release notes](https://github.com/leanprover/reference-manual/blob/main/Manual/Releases/v4_34_0.lean#L41-L60) document kernel and runtime corrections since 4.33.0. The port carries no claim of equivalent cross-version verification.
