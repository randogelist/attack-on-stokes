# The_end_of_rh — RH-family tree

Branch: main. RH-only downward chain is the primary focus.
All RH-family endpoint folders are **one layer**, directly beneath this
package; the hierarchy is logical only. The opt-in axiomatic assembly has a matching conditional native work pass
at source d18363bb0ed1db4c636470e0aac3782fc15563fd. See [native evidence](RH_AXIOMATIC_NATIVE_WORK_PASS.md).

```text
The_end_of_rh/
├── UniversalRH/
├── GrandRH/
├── GeneralHeckeGRH/
├── DedekindRH/
├── GaloisDedekindRH/
├── AbelianDedekindRH/
├── DirichletGRH/
├── RiemannHypothesis/
├── CharacterRH/
├── FiniteHeckeGRH/
├── ArtinRH/
├── MotivicRH/
├── Attachments/
├── TheEndOfRH/
├── RHFamilyTree.lean
├── RHFamilyTreeAxiomatic.lean
└── RH_AXIOMS.md
```

Each RH folder contains its actual Statement.lean, available incoming
proofs, and any local axiom inputs. Master and certificates are separate
in [Attachments/](Attachments/).

## Main theorem entries

- [RHFamilyTree.lean](RHFamilyTree.lean): original default, with explicit provider arguments.
- [RHFamilyTreeAxiomatic.lean](RHFamilyTreeAxiomatic.lean): opt-in conditional axiom closure on one fixed family.

```lean
theorem RH_DOWNWARDS_CHAIN_OF_AXIOMS
    (h : UNIVERSAL_RH selectedUniversal) :
    RHOnlyResults selectedUniversal selectedFamilies
```

The latter uses six provider axioms and one fixed family-data declaration.
No RH-level conclusion is axiomatized. All previous capstones and
module names are retained; the original Master assemblies remain explicit
nondefault targets. The seven new declarations are indexed in
[RH_AXIOMS.md](RH_AXIOMS.md).

## Dedekind research root (opt-in)

[RE_DEDEKIND_RH](DedekindRH/ResearchAxiom.lean) is the admitted literal
all-number-field research axiom with no hypotheses. The separate
[DedekindRHResearch.lean](DedekindRHResearch.lean) entry assembles its
lower branch without assuming Universal RH or Master. See
[RH_RESEARCH_AXIOMS.md](RH_RESEARCH_AXIOMS.md) for the exact premises.
This target passed native compilation at 58ec124ee1602b093f80d912c5a527718b110c71.
See [exact evidence](DEDEKIND_RESEARCH_NATIVE_WORK_PASS.md). The prior
Universal-root native pass is unaffected.

## Active axiom contraction

[RHFamilyTreeContracted.lean](RHFamilyTreeContracted.lean) is the new
full-family research receiver. RHAX01–03 are excluded from its imports.
The lower Dedekind-rooted branch retains RE_DEDEKIND_RH and RHAX00,
RHAX04, RHAX05, RHAX06. The literal branch requires only
RE_DEDEKIND_RH and RHAX06. The upper branches of the full tree still
require Universal RH on the fixed selected family.
See [RH_AXIOM_CONTRACTION.md](RH_AXIOM_CONTRACTION.md).
The original seven-provider Universal-root target is retained as a legacy
option. The new contraction is prepared, not yet native verified.

## Index and evidence

- [RH_FAMILY_TREE.md](RH_FAMILY_TREE.md): logical hierarchy.
- [RH_ONLY_CHAIN.md](RH_ONLY_CHAIN.md): original conditional statement.
- [ENDPOINT_INDEX.txt](ENDPOINT_INDEX.txt): current source owners.
- [RH_FAMILY_LAYOUT.json](RH_FAMILY_LAYOUT.json): flat physical paths.
- [B-Tier.txt](B-Tier.txt): historical analytical derivation.
- [CYCLE_01.md](CYCLE_01.md), [CYCLE_02.md](CYCLE_02.md), [CYCLE_03.md](CYCLE_03.md): historical source and native evidence.

## Logical boundary and outstanding work

The abstract Universal and Grand families use the original project types.
General Hecke, finite-order Hecke, Artin and motivic declarations are
represented-family endpoints, NOT claims of a constructed complete literal
automorphic or motivic family. Their actual full coverage, analytic
normalization, and Artin signed-order realization remain explicit work.
No arbitrary zero set is identified with all genuine L-functions.

Dedekind all-field/Galois/abelian endpoints quantify over literal number
fields in Type, with actual Mathlib ideal-counting zeta agreement and
nonvacuous analytic continuation. Coverage provides existence and a
zero-preserving readout for every continuation. Native identification of
all number fields and the classical boundary zero-free theorem are
additional work for a formulation beyond the open-strip statement.
Dirichlet GRH is the existing literal primitive open-strip proposition.
Classical RH is exactly Mathlib's RiemannHypothesis, with the standard
left-half-plane exclusion proof adapted from the retained historical source.

The provider packet has no RH-level inhabitant. It requires the downward
zero covers and literal class-field, Brauer signed-order and cyclotomic
factorization data. Those classical theorems justify the B-Tier paper
argument but have not been formalized in full here. Coverage of the same
fixed U cannot be obtained by silently extending U after assuming Master.
Artin conclusion excludes off-line signed orders, not poles on the line.

Categorical endpoint is the bijective underlying real-locus inclusion,
not a new formal CategoryTheory adjunction. Historical AHVR,
RH_HILBERT_LIMIT and number-field AHVRPNT are separately recorded WA
certificate attachments, not additional asserted RH-family propositions.
Their exact receiving interfaces must be recovered before adding them to
the aggregate.

## Native configuration

Lean 4.33.0 and dependency pins unchanged. Existing explicit module
targets are retained with the flat RH endpoint source library and
separate attachment sources. Default target: RHFamilyTree.
Opt-in target: +RHFamilyTreeAxiomatic:leanArts. Its matching source-bound
native result is recorded in RH_AXIOMATIC_NATIVE_WORK_PASS.md; no other
revision or stronger evidence stage is certified. Project goal and provider
pin remain unchanged.
